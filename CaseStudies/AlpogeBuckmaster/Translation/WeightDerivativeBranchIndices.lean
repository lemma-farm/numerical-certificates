import Translation.WeightDerivativeOriginEvaluation
import Certificate.WeightDerivativeBoundMap
import Auxiliary.SplineMesh
import Mathlib.Data.List.ProdSigma

namespace AlpogeBuckmaster.Translation.WeightEnclosure
open NumericalCertificates RealNode ComplexNode Splines PlaneJoins
open Breakdown Breakdown.CellCert.GivenFields
open private WeightBranch weightBranches from Certificate.WeightDerivativeBoundMap
noncomputable section

theorem decodedRadialCount (b : ScalarBlock width) (w : Tensor (CVec width)) (decay : ℕ)
    (upper : Bool) :
    cellCount (if upper then (decodeScalar b decay w).upper
      else (decodeScalar b decay w).lower).mesh.tBreaks = b.radial := by
  rw [scalar_decode_eq]
  cases upper <;> simp only [PlaneJoins.decode,decodeHalf,ite_true,Bool.false_eq_true,ite_false] <;>
    exact cellCount_ofFn ((scalarTables b w).get .here)

theorem decodedHeightCount (b : ScalarBlock width) (w : Tensor (CVec width)) (decay : ℕ)
    (upper : Bool) :
    cellCount (if upper then (decodeScalar b decay w).upper
      else (decodeScalar b decay w).lower).mesh.xBreaks = if upper then b.upper else b.lower := by
  rw [scalar_decode_eq]
  cases upper
  · simp only [PlaneJoins.decode,decodeHalf,Bool.false_eq_true,ite_false]
    exact cellCount_ofFn ((scalarTables b w).get (.next (.next .here)))
  · simp only [PlaneJoins.decode,decodeHalf,ite_true]
    exact cellCount_ofFn ((scalarTables b w).get (.next .here))

def branchIndex (b : ScalarBlock width) (w : Tensor (CVec width)) (decay : ℕ) :
    WeightBranch b → ScalarCellIndex (decodeScalar b decay w)
  | .inl (i,j) => ⟨true,Fin.cast (decodedRadialCount b w decay true).symm i,
      Fin.cast (decodedHeightCount b w decay true).symm j⟩
  | .inr (i,j) => ⟨false,Fin.cast (decodedRadialCount b w decay false).symm i,
      Fin.cast (decodedHeightCount b w decay false).symm j⟩

private theorem mem_weightBranches (b : ScalarBlock width) (i : WeightBranch b) :
    i ∈ weightBranches b := by
  cases i with
  | inl p =>
    rcases p with ⟨i,j⟩
    apply List.mem_append_left
    exact List.mem_map.mpr ⟨(i,j),List.mem_product.mpr ⟨List.mem_finRange i,List.mem_finRange j⟩,rfl⟩
  | inr p =>
    rcases p with ⟨i,j⟩
    apply List.mem_append_right
    exact List.mem_map.mpr ⟨(i,j),List.mem_product.mpr ⟨List.mem_finRange i,List.mem_finRange j⟩,rfl⟩

theorem branchIndices_toFinset (b : ScalarBlock width) (w : Tensor (CVec width)) (decay : ℕ) :
    ((weightBranches b).map (branchIndex b w decay)).toFinset = Finset.univ := by
  classical
  ext a
  simp only [List.mem_toFinset,Finset.mem_univ,iff_true,List.mem_map]
  rcases a with ⟨upper,i,j⟩
  cases upper
  · let row : WeightBranch b := .inr
        (Fin.cast (decodedRadialCount b w decay false) i, Fin.cast (decodedHeightCount b w decay false) j)
    exact ⟨row,mem_weightBranches b row,by simp [branchIndex,row]⟩
  · let row : WeightBranch b := .inl
        (Fin.cast (decodedRadialCount b w decay true) i, Fin.cast (decodedHeightCount b w decay true) j)
    exact ⟨row,mem_weightBranches b row,by simp [branchIndex,row]⟩

private theorem getD_knot (k : Tensor (Vec n)) (i : Fin n) :
    (List.ofFn (k ∘ vecCoord)).getD i.val 0 = k (vecCoord i) := by
  rw [List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using i.isLt),List.getElem_ofFn]
  rfl

theorem branchIndex_inl_closure (b : ScalarBlock width) (w : Tensor (CVec width)) (decay : ℕ)
    (P : ChartParams) (y : Space) (i : Fin b.radial) (j : Fin b.upper) :
    let tables := scalarTables b w
    let tk := tables.get .here
    let xk := tables.get (.next .here)
    (branchIndex b w decay (.inl (i,j))).InClosure P y ↔
      0 ≤ y 2 ∧ chartT P y ∈ Set.Icc (tk (vecCoord i.castSucc)) (tk (vecCoord i.succ)) ∧
        (heightJet true).value y ∈ Set.Icc (xk (vecCoord j.castSucc)) (xk (vecCoord j.succ)) := by
  intro tables tk xk
  simp only [branchIndex,ScalarCellIndex.InClosure,ite_true,Fin.val_cast]
  have t : (decodeScalar b decay w).upper.mesh.tBreaks = List.ofFn (tk ∘ vecCoord) := rfl
  have x : (decodeScalar b decay w).upper.mesh.xBreaks = List.ofFn (xk ∘ vecCoord) := rfl
  have tl := getD_knot tk i.castSucc
  have tr := getD_knot tk i.succ
  have xl := getD_knot xk j.castSucc
  have xr := getD_knot xk j.succ
  simp only [Fin.val_castSucc,Fin.val_succ] at tl tr xl xr
  rw [t,x,tl,tr,xl,xr]

theorem branchIndex_inr_closure (b : ScalarBlock width) (w : Tensor (CVec width)) (decay : ℕ)
    (P : ChartParams) (y : Space) (i : Fin b.radial) (j : Fin b.lower) :
    let tables := scalarTables b w
    let tk := tables.get .here
    let xk := tables.get (.next (.next .here))
    (branchIndex b w decay (.inr (i,j))).InClosure P y ↔
      0 ≤ -y 2 ∧ chartT P y ∈ Set.Icc (tk (vecCoord i.castSucc)) (tk (vecCoord i.succ)) ∧
        (heightJet false).value y ∈ Set.Icc (xk (vecCoord j.castSucc)) (xk (vecCoord j.succ)) := by
  intro tables tk xk
  simp only [branchIndex,ScalarCellIndex.InClosure,Bool.false_eq_true,ite_false,Fin.val_cast]
  have t : (decodeScalar b decay w).lower.mesh.tBreaks = List.ofFn (tk ∘ vecCoord) := rfl
  have x : (decodeScalar b decay w).lower.mesh.xBreaks = List.ofFn (xk ∘ vecCoord) := rfl
  have tl := getD_knot tk i.castSucc
  have tr := getD_knot tk i.succ
  have xl := getD_knot xk j.castSucc
  have xr := getD_knot xk j.succ
  simp only [Fin.val_castSucc,Fin.val_succ] at tl tr xl xr
  rw [t,x,tl,tr,xl,xr]

end
end AlpogeBuckmaster.Translation.WeightEnclosure
