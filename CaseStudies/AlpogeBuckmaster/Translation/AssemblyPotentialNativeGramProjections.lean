import Translation.AssemblyCellCouplingStatic
import Translation.AssemblyEntryChecksNativeScalarMaps
import Translation.CellReductionPivotArithmetic
import Translation.AssemblyPotentialNativeGram
import Translation.AssemblyPotentialNativeNormal

namespace AlpogeBuckmaster.Translation.AssemblyPotential.Packed
open NumericalCertificates RealNode ComplexNode TreeCandidate.Program
open Breakdown.CertCell CellCalculus Assembly CellCalculusRecord
open AssemblyCellBlocks AssemblyCellBlocks.Packed
open AssemblyElimination (matrixTable)
open TreeCandidate.Packed (complexMatrix realMatrix)
open CellReductionCredit (ScalarMap scalarAt constant)
open CellReductionPivot (entry binary)
open private matrixEta from Translation.AssemblyGammaNativeResiduals
noncomputable section

variable {D : CellLayerData k U e m} {R : CellCalculusEntry D} {L : Axes D R}

private theorem table_decodeSquare (e : V ≃ Fin n) (q : Tensor (CMat n n)) :
    matrixTable e (decodeSquare e q) = q := by
  funext o
  let i : Fin n := o 0
  let j : Fin n := o 1
  change q (pairCoord (e (e.symm i)) (e (e.symm j))) = q o
  exact congrArg q ((congrArg₂ (fun x y : Fin n => pairCoord x y) (e.apply_symm_apply i)
    (e.apply_symm_apply j)).trans (matrixEta o))

def portMatrix (s : AssemblyCouplingPacked.Layout P L) (K : Fin D.mesh.count) :
    Values P (CMat (L.cell K).vars (L.cell K).vars) :=
  (s.data K).pipeMaps (complexMatrix (s.offset K 1))

theorem portMatrix_eval (s : AssemblyCouplingPacked.Layout P L) (w : Tensor P) (K : Fin D.mesh.count) :
    (portMatrix s K).eval (.cons w .nil) = .cons
      (matrixTable (L.var K) ((AssemblyCouplingPacked.decode s w).potential K).portForm) .nil := by
  unfold portMatrix
  rw [TensorMap.pipeMaps_eval,readTuple (s.data K) w]
  let kernel : Values (AssemblyCouplingPacked.Data (L.cell K).vars
      (Fintype.card (L.cell K).modes) (s.codes K).groups k) (CMat (L.cell K).vars (L.cell K).vars) :=
    complexMatrix (s.offset K 1)
  rw [readTuple kernel (TreeCandidate.Program.read (s.data K) w)]
  exact congrArg (fun q : Tensor (CMat (L.cell K).vars (L.cell K).vars) =>
    Tuple.cons q .nil) (table_decodeSquare (L.var K)
      (TreeCandidate.Program.read kernel (TreeCandidate.Program.read (s.data K) w))).symm

def groupBalanceMap (s : AssemblyCouplingPacked.Layout P L) (K : Fin D.mesh.count)
    (g : Fin (s.codes K).groups) : ScalarMap P :=
  entry ((s.data K).pipeMaps (realMatrix (s.offset K 4) : Values _ (Mat (s.codes K).groups 6))) g 2

theorem groupBalanceMap_at (s : AssemblyCouplingPacked.Layout P L) (w : Tensor P)
    (K : Fin D.mesh.count) (g : Fin (s.codes K).groups) :
    scalarAt (groupBalanceMap s K g) w = ((AssemblyCouplingPacked.decode s w).potential K).groupBalance g := by
  rw [groupBalanceMap,CellReductionPivot.entry_eval,TensorMap.pipeMaps_eval,readTuple (s.data K) w]
  rfl

def balanceMap (s : AssemblyCouplingPacked.Layout P L) (K : Fin D.mesh.count)
    (ι : ℤ × ℤ) (j : Fin 2) : ScalarMap P :=
  if h : ι ∈ (L.cell K).modes then
    entry ((s.data K).pipeMaps (realMatrix (s.offset K 3) : Values _ (Mat _ 2)))
      ((L.cell K).modeIndex ⟨ι,h⟩) j
  else constant 0

theorem balanceMap_at (s : AssemblyCouplingPacked.Layout P L) (w : Tensor P)
    (K : Fin D.mesh.count) (ι : ℤ × ℤ) (j : Fin 2) :
    scalarAt (balanceMap s K ι j) w =
      ![((AssemblyCouplingPacked.decode s w).potential K).strainBalance ι,
        ((AssemblyCouplingPacked.decode s w).potential K).velBalance ι] j := by
  let a := L.cell K
  let t : Tensor (Mat (Fintype.card a.modes) 2) :=
    TreeCandidate.Program.read (realMatrix (s.offset K 3)) (TreeCandidate.Program.read (s.data K) w)
  change scalarAt (balanceMap s K ι j) w = ![realColumn a t 0 ι,realColumn a t 1 ι] j
  unfold balanceMap realColumn CellAxes.lookup
  by_cases h : ι ∈ a.modes
  · rw [dite_eq_left h,dite_eq_left h,dite_eq_left h,CellReductionPivot.entry_eval,
      TensorMap.pipeMaps_eval,readTuple (s.data K) w]
    fin_cases j <;> rfl
  · rw [dite_eq_right h,dite_eq_right h,dite_eq_right h,CellReductionCredit.constant_eval]
    fin_cases j <;> rfl

def invBalanceMap (s : AssemblyCouplingPacked.Layout P L) (K : Fin D.mesh.count)
    (ι : ℤ × ℤ) (j : Fin 12) : ScalarMap P :=
  binary .div (constant 1) (balanceMap s K ι (if j.val < 9 then 0 else 1))

theorem invBalanceMap_at (s : AssemblyCouplingPacked.Layout P L) (w : Tensor P)
    (K : Fin D.mesh.count) (ι : ℤ × ℤ) (j : Fin 12) :
    scalarAt (invBalanceMap s K ι j) w =
      (if j.val < 9 then ((AssemblyCouplingPacked.decode s w).potential K).strainBalance ι
      else ((AssemblyCouplingPacked.decode s w).potential K).velBalance ι)⁻¹ := by
  simp only [invBalanceMap,CellReductionPivot.binary_eval,CellReductionCredit.constant_eval,
    CellReductionPivot.Arithmetic.scalar,balanceMap_at,Int.cast_one,one_div]
  split <;> rfl

def keptMatrix (L : Axes D R) (block : Values P (CVec (AssemblyCellBlocks.Packed.width L)))
    (K : Fin D.mesh.count) : Values P (CMat (L.cell K).vars (L.cell K).vars) :=
  block.pipeMaps (complexMatrix (AssemblyEntryChecksNative.blockFieldOffset L K 0))

theorem keptMatrix_eval (L : Axes D R) (block : Values P (CVec (AssemblyCellBlocks.Packed.width L)))
    (cs : ∀ K, AssemblyCellBlocks.Packed.Codes (L.cell K)) (w : Tensor P)
    (actuator : Fin D.mesh.count → ℕ → ℝ → Breakdown.Space → Breakdown.Space) (K : Fin D.mesh.count) :
    (keptMatrix L block K).eval (.cons w .nil) = .cons (matrixTable (L.var K)
      ((decodeAssembly L (AssemblyCellBlocks.Packed.tables L cs block w) actuator).blocks K).potentialKept) .nil := by
  unfold keptMatrix
  rw [TensorMap.pipeMaps_eval,readTuple block w]
  let kernel : Values (CVec (AssemblyCellBlocks.Packed.width L)) (CMat (L.cell K).vars (L.cell K).vars) :=
    complexMatrix (AssemblyEntryChecksNative.blockFieldOffset L K 0)
  rw [readTuple kernel (TreeCandidate.Program.read block w)]
  exact congrArg (fun q : Tensor (CMat (L.cell K).vars (L.cell K).vars) =>
    Tuple.cons q .nil) (table_decodeSquare (L.var K)
      (TreeCandidate.Program.read kernel (TreeCandidate.Program.read block w))).symm

end
end AlpogeBuckmaster.Translation.AssemblyPotential.Packed
