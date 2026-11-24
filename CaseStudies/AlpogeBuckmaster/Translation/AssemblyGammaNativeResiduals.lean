import Certificate.AssemblyGammaNativeResiduals
import Translation.AssemblyGammaNative
import Auxiliary.TreeGaugeKernel
import Translation.PlaneJoins
import Translation.TreeCandidateProgramTools
import Auxiliary.EnergyLeafLowSlots
import Auxiliary.ComplexCoordinates

namespace AlpogeBuckmaster.Translation.AssemblyGamma
open NumericalCertificates RealNode ComplexNode TreeCandidate.Program
open Breakdown.CertCell CellCalculus Assembly AssemblyCellBlocks AssemblyElimination
open Matrix CellCalculusRecord
open ComplexNode.CoordinateEvaluation (gate_cast)
open private gramCoord from Translation.AssemblyGamma
open private sum_cons from Auxiliary.EnergyLeafLowSlots
open private one from Translation.AppendBlock
open private adjointRange realEntries from Certificate.AssemblyGammaNativeResiduals
noncomputable section

private abbrev complexGate (i j : Fin n) : ℤ := ComplexNode.CoordinateEvaluation.gate i j

private def matrixEntries (a : Matrix (Fin m) (Fin n) ℂ) : Tensor (CMat m n) :=
  fun o => a (o 0) (o 1)

private theorem matrixEta (o : Coord [m,n]) : pairCoord (o 0) (o 1) = o := by
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  exact Fin.cases rfl (fun j' => Fin.elim0 j') j

set_option maxHeartbeats 500000 in
theorem gammaSlice_eval (v : Tensor ⟨.complex,[m,cols,cols]⟩) (mode : Fin m) :
    (gammaSlice m cols mode).eval (.cons v .nil) =
      .cons (fun o => v (PlaneJoins.consCoord mode o)) .nil := by
  apply congrArg (fun a : Tensor (CMat cols cols) => Tuple.cons a .nil)
  funext o
  let i : Fin cols := o 0
  let j : Fin cols := o 1
  change (∑ a : Coord [m,cols,cols], (complexGate (a 0) mode : ℂ) * v a *
    (complexGate i (a 1) : ℂ) * (complexGate j (a 2) : ℂ)) = _
  rw [sum_cons]
  simp_rw [sumMatrix]
  change (∑ l : Fin m, ∑ a : Fin cols, ∑ b : Fin cols,
    (complexGate l mode : ℂ) * v (PlaneJoins.consCoord l (pairCoord a b)) * (complexGate i a : ℂ) * (complexGate j b : ℂ)) = _
  simp only [complexGate,gate_cast,ite_mul,mul_ite,one_mul,mul_one,zero_mul,mul_zero,
    Finset.sum_ite_eq,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  exact congrArg (fun c => v (PlaneJoins.consCoord mode c)) (matrixEta o)

private theorem complexProduct_eval (a : Matrix (Fin m) (Fin n) ℂ) (b : Matrix (Fin n) (Fin p) ℂ) :
    (TreeGauge.complexProduct m n p).eval (.cons (matrixEntries a) (.cons (matrixEntries b) .nil)) =
      .cons (matrixEntries (a*b)) .nil := by
  let out := (TreeGauge.complexProduct m n p).eval (.cons (matrixEntries a) (.cons (matrixEntries b) .nil))
  refine (one out).trans (congrArg (fun v => Tuple.cons v .nil) ?_)
  funext o
  let i : Fin m := o 0
  let j : Fin p := o 1
  have h := TreeGauge.productValue_at (matrixEntries a) (matrixEntries b) i j
  change out.get .here (pairCoord i j) = _ at h
  rw [show pairCoord i j = o from matrixEta o] at h
  change out.get .here o = (a*b) i j
  rw [Matrix.mul_apply]
  exact h

private theorem adjointRange_eval (a : Matrix (Fin n) (Fin r) ℂ) :
    (adjointRange n r).eval (.cons (matrixEntries a) .nil) = .cons (matrixEntries aᴴ) .nil := by
  apply congrArg (fun b : Tensor (CMat r n) => Tuple.cons b .nil)
  funext o
  let j : Fin n := o 1
  let i : Fin r := o 0
  change (∑ u : Coord [n,r], star (a (u 0) (u 1)) * (complexGate j (u 0) : ℂ) * (complexGate i (u 1) : ℂ)) = _
  rw [sumMatrix]
  change (∑ x : Fin n, ∑ y : Fin r, star (a x y) * (complexGate j x : ℂ) * (complexGate i y : ℂ)) = star (a j i)
  simp only [complexGate,gate_cast,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]

private theorem realEntries_eval (a : Matrix (Fin r) (Fin r) ℂ) :
    (realEntries r).eval (.cons (matrixEntries a) .nil) = .cons (matrixEntries (a.map fun z => (z.re : ℂ))) .nil := by
  apply congrArg (fun b : Tensor (CMat r r) => Tuple.cons b .nil)
  funext o
  let i : Fin r := o 0
  let j : Fin r := o 1
  change (∑ u : Coord [r,r], ((a (u 0) (u 1)).re : ℂ) * (complexGate i (u 0) : ℂ) * (complexGate j (u 1) : ℂ)) = _
  rw [sumMatrix]
  change (∑ x : Fin r, ∑ y : Fin r, ((a x y).re : ℂ) * (complexGate i x : ℂ) * (complexGate j y : ℂ)) = ((a i j).re : ℂ)
  simp only [complexGate,gate_cast,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]

theorem realDifference_eval (a b : Tensor (CMat n n)) :
    (realDifference n).eval (.cons a (.cons b .nil)) = .cons (fun o => (((a o).re-(b o).re : ℝ) : ℂ)) .nil := by
  apply congrArg (fun c : Tensor (CMat n n) => Tuple.cons c .nil)
  funext o
  let i : Fin n := o 0
  let j : Fin n := o 1
  change (∑ u : Coord [n,n], ∑ v : Coord [n,n],
    (((a u).re-(b v).re : ℝ) : ℂ) * (complexGate i (u 0) : ℂ) * (complexGate j (u 1) : ℂ) *
      (complexGate i (v 0) : ℂ) * (complexGate j (v 1) : ℂ)) = _
  simp_rw [sumMatrix]
  change (∑ x : Fin n, ∑ y : Fin n, ∑ p : Fin n, ∑ q : Fin n,
    (((a (pairCoord x y)).re-(b (pairCoord p q)).re : ℝ) : ℂ) * (complexGate i x : ℂ) * (complexGate j y : ℂ) *
      (complexGate i p : ℂ) * (complexGate j q : ℂ)) = _
  simp only [complexGate,gate_cast,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true,
    show pairCoord i j = o from matrixEta o]

/-- Exact real form on the supplied native row columns. -/
theorem keptRestriction_eval (b : Matrix (Fin n) (Fin r) ℂ) (a : Matrix (Fin n) (Fin n) ℂ) :
    (keptRestriction n r).eval (.cons (matrixEntries b) (.cons (matrixEntries a) .nil)) =
      .cons (matrixEntries ((bᴴ*a*b).map fun z => (z.re : ℂ))) .nil := by
  unfold keptRestriction
  simp only [TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval]
  have l : (.ret (.cons .here .nil) : TensorMap [CMat n r,CMat n n] [CMat n r]).eval
      (.cons (matrixEntries b) (.cons (matrixEntries a) .nil)) = .cons (matrixEntries b) .nil := rfl
  have r : (.ret (.cons (.next .here) .nil) : TensorMap [CMat n r,CMat n n] [CMat n n]).eval
      (.cons (matrixEntries b) (.cons (matrixEntries a) .nil)) = .cons (matrixEntries a) .nil := rfl
  rw [l,r,adjointRange_eval]
  simp only [Tuple.append,complexProduct_eval,realEntries_eval]

private theorem restriction_reindex {V : Type} [Fintype V] (e : V ≃ Fin n)
    (B : Matrix V (Fin r) ℂ) (F : Matrix V V ℂ) :
    (B.submatrix e.symm id)ᴴ * F.submatrix e.symm e.symm * B.submatrix e.symm id = Bᴴ * F * B := by
  change (Bᴴ).submatrix id e.symm * F.submatrix e.symm e.symm * B.submatrix e.symm id = _
  simp only [submatrix_mul_equiv, submatrix_id_id]


private theorem keptRestriction_read {V : Type} [Fintype V]
    (e : V ≃ Fin n) (B : Matrix V (Fin r) ℂ) (F : Matrix V V ℂ)
    (cols : Values P (CMat n r)) (form : Values P (CMat n n)) (w : Tensor P)
    (hcols : read cols w = matrixEntries (B.submatrix e.symm id))
    (hform : read form w = matrixEntries (F.submatrix e.symm e.symm)) :
    read ((cols.pairMaps form).pipeMaps (keptRestriction n r)) w =
      matrixEntries ((Bᴴ * F * B).map fun z => (z.re : ℂ)) := by
  rw [read_pairKernel, hcols, hform, keptRestriction_eval, restriction_reindex]
  rfl

variable {D : CellLayerData k C e m} {R : CellCalculusEntry D} {L : Axes D R}

/-- The reference Gram matrix is the exact weight-indexed subtable of the
coupling candidate. -/
def gammaReferenceMap (l : AssemblyCouplingPacked.Layout P L) (K : Fin D.mesh.count)
    (ι : (L.cell K).modes) : TensorMap [P] [CMat (k+k) (k+k)] :=
  ((l.data K).pipeMaps (AssemblyCouplingPacked.gammaMatrices (l.offset K 6))).pipeMaps
    (gammaSlice _ _ ((L.cell K).modeIndex ι))

set_option maxHeartbeats 550000 in
theorem gammaReferenceMap_eval (l : AssemblyCouplingPacked.Layout P L) (w : Tensor P) (K : Fin D.mesh.count)
    (ι : (L.cell K).modes) :
    (gammaReferenceMap l K ι).eval (.cons w .nil) =
      .cons (matrixTable finSumFinEquiv (((AssemblyCouplingPacked.decode l w).pairing K).gammaGram ι.val)) .nil := by
  unfold gammaReferenceMap
  rw [TensorMap.pipeMaps_eval,TensorMap.pipeMaps_eval,projection_tuple (l.data K),
    projection_tuple (AssemblyCouplingPacked.gammaMatrices (l.offset K 6)),gammaSlice_eval]
  apply congrArg (fun a : Tensor (CMat (k+k) (k+k)) => Tuple.cons a .nil)
  funext o
  let i : Fin (k+k) := o 0
  let j : Fin (k+k) := o 1
  have h := AssemblyCouplingPacked.gammaGram_eq l w K ι.val ι.property
    (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)
  rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply] at h
  change _ = ((AssemblyCouplingPacked.decode l w).pairing K).gammaGram ι.val
    (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)
  rw [h]
  rfl

/-- Subtract the recomputed native Gram moments from the certified coupling
matrix and select the real part for the real row-vector comparison. -/
def gammaMarginMap (l : AssemblyCouplingPacked.Layout P L) (K : Fin D.mesh.count) (ι : (L.cell K).modes)
    (computed : TensorMap [P] [CMat (k+k) (k+k)]) : TensorMap [P] [CMat (k+k) (k+k)] :=
  ((gammaReferenceMap l K ι).pairMaps computed).pipeMaps (realDifference (k+k))

theorem gammaMarginMap_eval (l : AssemblyCouplingPacked.Layout P L) (w : Tensor P) (K : Fin D.mesh.count)
    (ι : (L.cell K).modes) (computed : TensorMap [P] [CMat (k+k) (k+k)]) (F : Matrix (Weight k) (Weight k) ℂ)
    (matchMoments : computed.eval (.cons w .nil) = .cons (matrixTable finSumFinEquiv F) .nil) :
    (gammaMarginMap l K ι computed).eval (.cons w .nil) =
      .cons (realGramTable (((AssemblyCouplingPacked.decode l w).pairing K).gammaGram ι.val - F)) .nil := by
  unfold gammaMarginMap
  rw [TensorMap.pipeMaps_eval,TensorMap.pairMaps_eval,gammaReferenceMap_eval,matchMoments]
  exact realDifference_eval _ _

end
end AlpogeBuckmaster.Translation.AssemblyGamma
