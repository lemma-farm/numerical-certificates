import Translation.AssemblyPotentialNativeDensity
import Translation.AssemblyPotentialNativeNormalChecks
import Translation.AssemblyPotentialNativeResidualMaps
import Translation.AssemblyPotentialNativeGram

namespace AlpogeBuckmaster.Translation.AssemblyPotential
open NumericalCertificates RealNode ComplexNode Matrix TreeCandidate.Program
open Breakdown.CertCell Breakdown.CellCert.CellAnalysis CellCalculus Assembly
open AssemblyGamma AssemblyElimination
open AssemblyRows (WeakMargins)
open CellReductionCredit (ScalarMap scalarAt)
open private matrixEntries matrixEta from Translation.AssemblyGammaNativeResiduals
open private wallArgs from Translation.AssemblyPotentialNativeNormal
open private sourceBasis from Translation.AssemblyPotentialSource
noncomputable section

private theorem matrixTable_of_entries {I : Type} (e : I ≃ Fin n) (M : Matrix I I ℂ)
    (f : Values P (CMat n n)) (w : Tensor P)
    (entries : ∀ i j, TreeCandidate.Program.read f w (pairCoord (e i) (e j)) = M i j) :
    f.eval (.cons w .nil) = .cons (matrixTable e M) .nil := by
  rw [readTuple f w]
  congr 1
  funext o
  let i : Fin n := o 0
  let j : Fin n := o 1
  have atPair : TreeCandidate.Program.read f w (pairCoord i j) = M (e.symm i) (e.symm j) := by
    simpa only [Equiv.apply_symm_apply] using entries (e.symm i) (e.symm j)
  exact (congrArg (TreeCandidate.Program.read f w) (matrixEta o)).symm.trans atPair

theorem rangeTable_of_entries {D : CellLayerData k U e m} {R : CellCalculusEntry D} {T : TreeEntry D R}
    (W : RowEntry D R T) (K : Fin D.mesh.count)
    (e : CellVars D R K ≃ Fin n) (column : RangeColumn T K ≃ Fin r)
    (f : Values P (CMat n r)) (w : Tensor P)
    (entries : ∀ i j, TreeCandidate.Program.read f w (pairCoord (e i) (column j)) =
      rowRangeMatrixWithHead W K (finiteHeadUnit K) i j) :
    f.eval (.cons w .nil) = .cons (matrixEntries ((nativeRange W K column).submatrix e.symm id)) .nil := by
  rw [readTuple f w]
  congr 1
  funext o
  let i : Fin n := o 0
  let j : Fin r := o 1
  have atPair : TreeCandidate.Program.read f w (pairCoord i j) =
      rowRangeMatrixWithHead W K (finiteHeadUnit K) (e.symm i) (column.symm j) := by
    simpa only [Equiv.apply_symm_apply] using entries (e.symm i) (column.symm j)
  exact (congrArg (TreeCandidate.Program.read f w) (matrixEta o)).symm.trans atPair

variable {D : CellLayerData k U e m} {R : CellCalculusEntry D} {T : TreeEntry D R}
  {L : AssemblyCellBlocks.Axes D R} {Q : CouplingEntries D R}

/-- The two potential Gram branches share the checked native range and the
same moment and projection tables. -/
structure MomentOperands (v : MomentViews P L Q) (width : Fin D.mesh.count → ℕ) where
  walls : Fin D.mesh.count → TensorMap [P] Walls
  axis : Fin D.mesh.count → Bool
  port : ∀ K, Values P (CMat (L.cell K).vars (L.cell K).vars)
  kept : ∀ K, Values P (CMat (L.cell K).vars (L.cell K).vars)
  groupBalance : ∀ K, Fin (Q.potential K).groupCount → ScalarMap P
  invBalance : ∀ K, D.mesh.resolved K → Fin 12 → ScalarMap P
  range : ∀ K, Values P (CMat (L.cell K).vars (width K))

structure MomentOperands.Matches {v : MomentViews P L Q} {width : Fin D.mesh.count → ℕ}
    (m : MomentOperands v width) (w : Tensor P) (A : AssemblyEntry D R) (W : RowEntry D R T)
    (column : ∀ K, RangeColumn T K ≃ Fin (width K)) : Prop where
  walls : ∀ K, (m.walls K).eval (.cons w .nil) = wallArgs (D.mesh.box K)
  axis : ∀ K, m.axis K = decide ((D.mesh.box K).r₁ = 0)
  port : ∀ K, (m.port K).eval (.cons w .nil) = .cons (matrixTable (L.var K) (Q.potential K).portForm) .nil
  kept : ∀ K, (m.kept K).eval (.cons w .nil) = .cons (matrixTable (L.var K) (A.blocks K).potentialKept) .nil
  groupBalance : ∀ K g, scalarAt (m.groupBalance K g) w = (Q.potential K).groupBalance g
  invBalance : ∀ K (ι : D.mesh.resolved K) (j : Fin 12), scalarAt (m.invBalance K ι j) w =
    (if j.val < 9 then (Q.potential K).strainBalance ι.val else (Q.potential K).velBalance ι.val)⁻¹
  range : ∀ K, (m.range K).eval (.cons w .nil) =
    .cons (matrixEntries ((nativeRange W K (column K)).submatrix (L.var K).symm id)) .nil

def MomentOperands.keptCertificate {v : MomentViews P L Q} {width : Fin D.mesh.count → ℕ}
    (m : MomentOperands v width) (K : Fin D.mesh.count) :
    Certificate P [R0,CVec (width K)] :=
  restrictedGramCertificate _ _ (m.range K)
    (v.keptResidualMap K (m.walls K) (m.port K) (m.kept K) (m.groupBalance K))

def MomentOperands.portCertificate {v : MomentViews P L Q} {width : Fin D.mesh.count → ℕ}
    (m : MomentOperands v width) (K : Fin D.mesh.count) :
    Certificate P [R0,CVec (width K)] :=
  restrictedGramCertificate _ _ (m.range K)
    (v.portResidualMap K (m.walls K) (m.axis K) (m.port K) (m.invBalance K))

set_option maxRecDepth 2200 in
set_option maxHeartbeats 1500000 in
/-- Finite density and port-column comparisons, fixed normal equations, and
the two raw Gram tests recover the full range replay on the shared data. -/
theorem MomentOperands.sound {v : MomentViews P L Q} {width : Fin D.mesh.count → ℕ}
    (m : MomentOperands v width) (w : Tensor P) (A : AssemblyEntry D R) (W : RowEntry D R T)
    (column : ∀ K, RangeColumn T K ≃ Fin (width K)) (can : Canonical Q) (mesh : IsCellMesh D.mesh)
    (data : m.Matches w A W column)
    (localPart : ∀ K, D.mesh.resolved K → Matrix (Fin 12) (Fin 12) Poly)
    (local_value : ∀ K ι p, p ∈ (D.mesh.box K).rect →
      evaluateMatrix (localPart K ι) p = (R.leaves K).localMatrix ι.val p)
    (densityTests : ∀ K term i j, CoefficientChecks (keptColumns Q localPart K term i j) (v.keptPolys w K term i j))
    (portFields : ∀ K ι j d, ∀ p ∈ (D.mesh.box K).rect, WeakMargins (fun _ : Fin 1 =>
      -‖tailUnweightedForm Q K ι j p (sourceBasis K d) -
      atPoint p ((v.portPolys w).field K ι j d)‖ ^ 2))
    (normal : ∀ K ι j d ab, let check := v.normalCertificate m.walls m.axis K ι j d ab
      IncludedAt w check.premise check.conclusion)
    (kept : ∀ K, let check := m.keptCertificate K; IncludedAt w check.premise check.conclusion)
    (port : ∀ K, let check := m.portCertificate K; IncludedAt w check.premise check.conclusion) :
    RangeMomentChecks A W width column v w := by
  refine ⟨?_,⟨portFields,v.normal_of_pass m.walls m.axis w mesh data.walls data.axis normal⟩,?_,?_⟩
  · intro K term z p hp
    exact keptChecks_of_coefficients can localPart local_value (S := fun _ _ => True)
      (v.keptPolys w) densityTests K term _ trivial p hp
  · intro K
    exact restrictedGramCertificate_sound (L.var K) (nativeRange W K (column K))
      (keptResidual A Q (v.keptPolys w) K) _ _ w (data.range K)
      (matrixTable_of_entries _ _ _ w
        (v.keptResidualMap_at w K _ _ _ _ A (mesh.box_valid K) (data.walls K)
          (data.port K) (data.kept K) (data.groupBalance K))) (kept K)
  · intro K
    exact restrictedGramCertificate_sound (L.var K) (nativeRange W K (column K))
      (portResidual Q (v.portPolys w) K) _ _ w (data.range K)
      (matrixTable_of_entries _ _ _ w
        (v.portResidualMap_at w K _ _ _ _ (mesh.box_valid K) (data.walls K) (data.axis K)
          (data.port K) (data.invBalance K))) (port K)

end
end AlpogeBuckmaster.Translation.AssemblyPotential
