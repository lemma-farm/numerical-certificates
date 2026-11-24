import Translation.AssemblyEliminationProgramSound
import Translation.AssemblyPotentialNativeGram
import Translation.CellReductionCoverCertificate

namespace AlpogeBuckmaster.Translation.AssemblyCellBlocks.Packed
open NumericalCertificates RealNode ComplexNode TreeCandidate.Program
open Breakdown.CertCell CellCalculus Assembly
open AssemblyElimination
open AssemblyPotential (restrictedGramCertificate restrictedGramCertificate_sound)
open CellReduction (SharedRows)
open private gramArgs from Translation.AssemblyPotentialNativeMomentKernel
open private gramArgs_eval from Translation.AssemblyPotentialNativeGram
open private matrixEntries from Translation.AssemblyGammaNativeResiduals
noncomputable section
variable {vars rows cols degree : Fin n → ℕ}

/-- The common rectangular row coordinates and the computed forms are fixed
as maps before the row, basis, and cell tensors are quantified. -/
structure FormViews (P : TensorTy) (vars rows cols degree : Fin n → ℕ) where
  range : ∀ K, Values P (CMat (vars K) (cols K))
  remainder : ∀ K, Values P (CMat (vars K) (vars K))
  dominance : ∀ K, Values P (CMat (rows K) (rows K))
  zeroError : ∀ K, Label → Fin 9 → Fin (cols K) → Values P (CMat (degree K + 2) (degree K + 2))

def weakFormCertificate (a : Values P (CMat n n)) : Certificate P [R0,CVec n] :=
  let q := gramArgs a
  let raw := weakForm n
  ⟨⟨raw.premise.shapes, q.pipeMaps raw.premise.residuals⟩,
    ⟨raw.conclusion.shapes, q.pipeMaps raw.conclusion.residuals⟩⟩

theorem weakFormCertificate_sound (a : Values P (CMat n n)) (w : Tensor P)
    (passes : IncludedAt w (weakFormCertificate a).premise (weakFormCertificate a).conclusion) :
    Passes (weakForm n) (TreeCandidate.Program.read a w) := by
  intro xs hx
  have eq := gramArgs_eval a w _ (readTuple a w) xs
  have hp : (weakFormCertificate a).premise.Mem w xs := by
    simpa only [weakFormCertificate, Region.Mem, TensorMap.pipeMaps_eval, eq] using hx
  simpa only [weakFormCertificate, Region.Mem, TensorMap.pipeMaps_eval, eq] using passes xs hp

def FormViews.cellChecks (F : FormViews P vars rows cols degree) (mesh : CellMesh.Layout n) (K : Fin n) :
    SharedRows P :=
  [⟨_,restrictedGramCertificate (vars K) (cols K) (F.range K) (F.remainder K)⟩,
    ⟨_,weakFormCertificate (F.dominance K)⟩,
    ⟨_, certificate (width := 0) [matrixZeroRegion (hermitianTable (F.dominance K))]⟩] ++
  ((mesh.cells K).band.toList.flatMap fun ι => (List.finRange 9).flatMap fun j =>
    (List.finRange (cols K)).map fun u =>
      ⟨_,certificate (width := 0) [matrixZeroRegion (F.zeroError K ι j u)]⟩)

def FormViews.checks (F : FormViews P vars rows cols degree) (mesh : CellMesh.Layout n) : SharedRows P :=
  (List.finRange n).flatMap (F.cellChecks mesh)

theorem FormViews.restrictedPass (F : FormViews P vars rows cols degree) (mesh : CellMesh.Layout n)
    (w : (F.checks mesh).certificate.witness) (K : Fin n) :
    let a := restrictedGramCertificate (vars K) (cols K) (F.range K) (F.remainder K)
    IncludedAt w.val a.premise a.conclusion := by
  intro a
  apply (F.checks mesh).pass w ⟨_,a⟩
  exact List.mem_flatMap.mpr ⟨K, List.mem_finRange K, by simp [FormViews.cellChecks, a]⟩

theorem FormViews.dominancePass (F : FormViews P vars rows cols degree) (mesh : CellMesh.Layout n)
    (w : (F.checks mesh).certificate.witness) (K : Fin n) :
    Passes (weakForm (rows K)) (TreeCandidate.Program.read (F.dominance K) w.val) ∧
    TreeGauge.EntriesVanish (fun o => TreeCandidate.Program.read (F.dominance K) w.val o -
      TreeGauge.adjointValue (TreeCandidate.Program.read (F.dominance K) w.val) o) := by
  let weak := weakFormCertificate (F.dominance K)
  let h := hermitianTable (F.dominance K)
  let tests : List (Region P (Tests 0)) := [matrixZeroRegion h]
  let cert := certificate tests
  have member {row : Σ T, Certificate P T} (atCell : row ∈ F.cellChecks mesh K) : row ∈ F.checks mesh :=
    List.mem_flatMap.mpr ⟨K,List.mem_finRange K,atCell⟩
  have wp := (F.checks mesh).pass w ⟨_,weak⟩ (member (by simp [FormViews.cellChecks, weak]))
  have hp := (F.checks mesh).pass w ⟨_,cert⟩ (member (by simp [FormViews.cellChecks, cert, tests, h]))
  let x : cert.witness := ⟨w.val,hp⟩
  refine ⟨weakFormCertificate_sound _ _ wp, ?_⟩
  have e := vanishes_of_mem tests x h (by simp [tests])
  exact (hermitianTable_read _ _) ▸ e

theorem FormViews.errorPass (F : FormViews P vars rows cols degree) (mesh : CellMesh.Layout n)
    (w : (F.checks mesh).certificate.witness) (K : Fin n)
    (ι : Label) (mem : ι ∈ (mesh.cells K).band) (j : Fin 9) (u : Fin (cols K)) :
    TreeGauge.EntriesVanish (TreeCandidate.Program.read (F.zeroError K ι j u) w.val) := by
  let a := F.zeroError K ι j u
  let tests : List (Region P (Tests 0)) := [matrixZeroRegion a]
  let cert := certificate tests
  have m : ⟨_,cert⟩ ∈ F.checks mesh := by
    apply List.mem_flatMap.mpr
    refine ⟨K,List.mem_finRange K,?_⟩
    apply List.mem_append_right
    apply List.mem_flatMap.mpr
    refine ⟨ι,Finset.mem_toList.mpr mem,?_⟩
    apply List.mem_flatMap.mpr
    exact ⟨j,List.mem_finRange j,List.mem_map.mpr ⟨u,List.mem_finRange u,rfl⟩⟩
  let x : cert.witness := ⟨w.val, (F.checks mesh).pass w ⟨_,cert⟩ m⟩
  exact vanishes_of_mem tests x a (by simp [tests])


private theorem restrictedPass_cast (e : c = c') (r : Values P (CMat n c)) (a : Values P (CMat n n))
    (w : Tensor P) (pass : let cert := restrictedGramCertificate n c r a
      IncludedAt w cert.premise cert.conclusion) :
    let cert := restrictedGramCertificate n c' (e ▸ r) a
    IncludedAt w cert.premise cert.conclusion := by
  subst c'
  exact pass

private theorem errorPass_cast (e : d = d') (a : Values P (CMat (d+2) (d+2))) (w : Tensor P)
    (pass : TreeGauge.EntriesVanish (TreeCandidate.Program.read a w)) :
    TreeGauge.EntriesVanish (TreeCandidate.Program.read (e ▸ a : Values P (CMat (d'+2) (d'+2))) w) := by
  subst d'
  exact pass

private theorem dominancePass_cast (e : r = r') (a : Values P (CMat r r)) (w : Tensor P)
    (pass : Passes (weakForm r) (TreeCandidate.Program.read a w) ∧
      TreeGauge.EntriesVanish (fun o => TreeCandidate.Program.read a w o -
        TreeGauge.adjointValue (TreeCandidate.Program.read a w) o)) :
    let data := TreeCandidate.Program.read (e ▸ a : Values P (CMat r' r')) w
    Passes (weakForm r') data ∧
      TreeGauge.EntriesVanish (fun o => data o - TreeGauge.adjointValue data o) := by
  subst r'
  exact pass

variable {D : CellLayerData k C e m} {R : CellCalculusEntry D} {K : Fin D.mesh.count}
variable {B : CellBlocks (CellVars D R K)}

/-- Soundness of the computed-form tests under exact evaluation on the same
coefficient axes. The links are identities of the concrete raw maps. -/
theorem FormViews.computedTests (F : FormViews P vars rows cols degree) (mesh : CellMesh.Layout n)
    (w : (F.checks mesh).certificate.witness) (i : Fin n) (t : EliminationTables K B)
    (varIndex : CellVars D R K ≃ Fin (vars i)) (hc : cols i = t.width)
    (hr : rows i = B.rowCount) (hd : degree i = t.degree) (bands : (mesh.cells i).band = D.mesh.band K)
    (range : ((hc ▸ F.range i : Values P (CMat (vars i) t.width))).eval (.cons w.val .nil) =
      .cons (matrixEntries (t.range.submatrix varIndex.symm id)) .nil)
    (remainder : (F.remainder i).eval (.cons w.val .nil) =
      .cons (matrixTable varIndex t.remainder) .nil)
    (dominance : TreeCandidate.Program.read (hr ▸ F.dominance i : Values P (CMat B.rowCount B.rowCount)) w.val =
      matrixTable (Equiv.refl _) t.rowDominance)
    (zeroError : ∀ (ι : D.mesh.band K) j (u : Fin t.width),
      TreeCandidate.Program.read (hd ▸ F.zeroError i ι.val j (u.cast hc.symm) :
        Values P (CMat (t.degree + 2) (t.degree + 2))) w.val = zeroErrorTable t ι j u) :
    ComputedFormTests t := by
  have cellPass := F.restrictedPass mesh w i
  have dom := dominancePass_cast hr (F.dominance i) w.val (F.dominancePass mesh w i)
  have err (ι : D.mesh.band K) j (u : Fin t.width) :=
    F.errorPass mesh w i ι.val (bands.symm ▸ ι.property) j (u.cast hc.symm)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have link := restrictedGramCertificate_sound varIndex t.range t.remainder
      (hc ▸ F.range i : Values P (CMat (vars i) t.width)) (F.remainder i) w.val range remainder
    exact link (restrictedPass_cast hc (F.range i) (F.remainder i) w.val cellPass)
  · intro ι j u
    rw [← zeroError]
    exact errorPass_cast hd _ _ (err ι j u)
  · rw [← dominance]
    exact dom.2
  · rw [← dominance]
    exact dom.1

end
end AlpogeBuckmaster.Translation.AssemblyCellBlocks.Packed
