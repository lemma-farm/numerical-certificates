import Translation.AssemblyEntryChecksNativeRows

namespace AlpogeBuckmaster.Translation.AssemblyEntryChecksNative

open NumericalCertificates RealNode ComplexNode TreeCandidate.Program
open Breakdown.CertCell CellCalculus Assembly
open AssemblyCellBlocks AssemblyBlindness AssemblyRows AssemblyElimination TreeGauge
open private labelValues from Translation.AssemblyRowConditions
open private kappaValues from Auxiliary.AssemblyRowWeights
noncomputable section

variable {D : CellLayerData k C e m} {R : CellCalculusEntry D} {T : TreeEntry D R}

def cellShape (L : Axes D R) (rank : Fin D.mesh.count → ℕ) (K : Fin D.mesh.count) : CellShape where
  rows := (L.cell K).rows
  columns := (L.cell K).vars
  tests := Fintype.card (TestedIndex D K)
  tested := Fintype.card (D.mesh.tested K)
  resolved := Fintype.card (D.mesh.resolved K)
  rank := rank K
  gauges := T.gauge.count
  pressure := Fintype.card (PressureDatum D R K)
  modes := Fintype.card (L.cell K).modes
  degree := (L.cell K).degree

private def matrixSlice {K : Fin D.mesh.count} (q : PressureDatum D R K ≃ Fin pressure)
    (v : CellVars D R K ≃ Fin columns)
    (M : Matrix (CellVars D R K) (CellVars D R K) ℂ) (right : Bool) :
    Tensor (CMat pressure columns) :=
  fun o =>
    let d := pressureCoord D R (q.symm (o 0))
    let j := v.symm (o 1)
    if right then M j d else M d j

private def pressureMatrix (A : AssemblyEntry D R) (U : CouplingEntries D R) (K : Fin D.mesh.count)
    (v : CellVars D R K ≃ Fin columns) (f : Fin 6) :
    Tensor (CMat (Fintype.card (PressureDatum D R K)) columns) :=
  let b := A.blocks K
  let q := Fintype.equivFin (PressureDatum D R K)
  matrixSlice q v (![b.potentialKept, b.pairingKept, (U.potential K).portForm] ⟨f.val / 2, by omega⟩)
    (f.val % 2 == 1)

private def pressureSource (L : Axes D R) (W : Tables L) (K : Fin D.mesh.count)
    (f : Fin 3) (i : Fin (Fintype.card (L.cell K).modes)) (j : Fin 12)
    (u : Fin ((L.cell K).degree + 1)) :
    Tensor (CMat (Fintype.card (PressureDatum D R K)) ((L.cell K).degree + 1)) :=
  let b := bandFields L W K
  let q := Fintype.equivFin (PressureDatum D R K)
  fun o => (![b.potential, b.pairing, b.map] f)
    ((L.cell K).modeIndex.symm i).val (pressureCoord D R (q.symm (o 0))) j u (o 1)

/-- Each replay map is identified with its finite table in the decoded entry,
including the exact pressure row and column slices. -/
structure CellMatches (L : Axes D R) (W : Tables L) (S : Seeds D R T)
    (F : WeightFactors (decodeEntries L W S).assembly rank) (K : Fin D.mesh.count)
    (a : CellMaps P (cellShape (T := T) L rank K)) (w : Tensor P) : Prop where
  owners : read a.owners w = ownershipKeys (rowAddress (decodeEntries L W S).assembly K)
  expected : read a.expected w = ownershipKeys (testedAddress ∘
    (Fintype.equivFin (TestedIndex D K)).symm)
  leak : read a.leak w = labelValues (D.mesh.tested K) ((decodeEntries L W S).assembly.blocks K).leakWeight
  strain : read a.strain w = labelValues (D.mesh.resolved K) ((decodeEntries L W S).assembly.blocks K).rowStrainCost
  velocity : read a.velocity w = labelValues (D.mesh.resolved K) ((decodeEntries L W S).assembly.blocks K).rowVelCost
  kappa : read a.kappa w = kappaValues ((decodeEntries L W S).assembly.blocks K).rowKappaCost (R.kappaCost K)
  remainder : read a.remainder w = weightRemainder (decodeEntries L W S).assembly
    (tailPolys L W S.actuatorModel) K
  weights : read a.weights w = F K
  tail : ∀ i, read (a.tail i) w =
    tailTable K ((decodeEntries L W S).assembly.blocks K) ((Fintype.equivFin (D.mesh.resolved K)).symm i)
  rowMap : read a.rowMap w = rowMapTable (decodeEntries L W S).assembly K (L.var K)
  gauge : read a.gauge w = gaugeTable T K (L.var K)
  head : read a.head w = headTable D R K (L.var K) (Fintype.equivFin (D.mesh.resolved K))
  pressureMatrix : ∀ i, read (a.pressureMatrix i) w =
    pressureMatrix (decodeEntries L W S).assembly (decodeEntries L W S).coupling K (L.var K) i
  pressureSource : ∀ f i j u, read (a.pressureSource f i j u) w = pressureSource L W K f i j u

variable {rank : Fin D.mesh.count → ℕ} {L : Axes D R} {W : Tables L} {S : Seeds D R T}
    {F : WeightFactors (decodeEntries L W S).assembly rank} {K : Fin D.mesh.count}
    {a : CellMaps P (cellShape (T := T) L rank K)} {w : Tensor P}

set_option maxHeartbeats 550000 in
theorem CellMatches.pressure (h : CellMatches L W S F K a w) (hp : a.Passes w) :
    PressureChecks (decodeEntries L W S).assembly (decodeEntries L W S).coupling K
      (Fintype.equivFin (PressureDatum D R K)) (L.var K) (L.cell K).modes (bandFields L W K) := by
  have mat (i : Fin 6) := hp.pressureMatrix i
  simp only [h.pressureMatrix] at mat
  have coef (f : Fin 3) (ι : (L.cell K).modes) (j : Fin 12) (u : Fin ((L.cell K).degree + 1)) :
      EntriesVanish (fun o : Coord [Fintype.card (PressureDatum D R K), (L.cell K).degree+1] =>
        (![ (bandFields L W K).potential, (bandFields L W K).pairing, (bandFields L W K).map ] f)
          ι.val (pressureCoord D R ((Fintype.equivFin (PressureDatum D R K)).symm (o 0))) j u (o 1)) := by
    let i := (L.cell K).modeIndex ι
    let shape := CMat (Fintype.card (PressureDatum D R K)) ((L.cell K).degree + 1)
    have proj : read (a.pressureSource f i j u) w = AssemblyEntryChecksNative.pressureSource L W K f i j u :=
      h.pressureSource f i j u
    have check : EntriesVanish (AssemblyEntryChecksNative.pressureSource L W K f i j u) :=
      Eq.mp (congrArg (fun p : Tensor shape => EntriesVanish p) proj) (hp.pressureSource f i j u)
    unfold AssemblyEntryChecksNative.pressureSource at check
    simp only [i, Equiv.symm_apply_apply] at check
    exact check
  exact ⟨⟨mat 0, mat 1⟩, ⟨mat 2, mat 3⟩, ⟨mat 4, mat 5⟩, coef 0, coef 1, coef 2⟩

theorem checked (checks : ∀ K, CellMaps P (cellShape (T := T) L rank K))
    (h : ∀ K, CellMatches L W S F K (checks K) w) (pass : ∀ K, (checks K).Passes w) :
    EntryChecks L W S F := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, fun K => (h K).pressure (pass K)⟩
  · intro K
    have p := (pass K).ownership
    rwa [(h K).owners, (h K).expected] at p
  · intro K
    have hl := (pass K).leak
    have hs := (pass K).strain
    have hv := (pass K).velocity
    have hk := (pass K).kappa
    rw [(h K).leak] at hl
    rw [(h K).strain] at hs
    rw [(h K).velocity] at hv
    rw [(h K).kappa] at hk
    exact ⟨⟨hl, hs, hv, trivial⟩, hk⟩
  · intro K
    have p := (pass K).weights
    rwa [(h K).remainder, (h K).weights] at p
  · intro K ι
    have p := (pass K).tail (Fintype.equivFin (D.mesh.resolved K) ι)
    rwa [(h K).tail (Fintype.equivFin (D.mesh.resolved K) ι), Equiv.symm_apply_apply] at p
  · intro K
    have p := (pass K).gauge
    rwa [(h K).rowMap, (h K).gauge] at p
  · intro K
    have p := (pass K).head
    rwa [(h K).rowMap, (h K).head] at p

end
end AlpogeBuckmaster.Translation.AssemblyEntryChecksNative
