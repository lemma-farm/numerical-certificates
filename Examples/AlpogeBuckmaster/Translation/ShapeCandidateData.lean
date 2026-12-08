import Certificate.ShapeCandidate
import Translation.PartialCandidate
import Translation.ShapeValues

namespace AlpogeBuckmaster.Translation.ShapeCandidate
open NumericalCertificates RealNode
open RowActuators (Layout)
open Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape
open Breakdown.CellReduction.Instantiation Breakdown.CellLayerSystem
open private checks from Translation.ShapeValues
noncomputable section

def baseData (s : Layout n) (w : Tensor (Data s)) : Tensor (RowActuators.Data s) :=
  ((baseInput s).eval (.cons w .nil)).get .here

def shapeData (s : Layout n) (w : Tensor (Data s)) : Tensor (ShapeValues.Data s.rowShift.shift) :=
  ((shapeInput s).eval (.cons w .nil)).get .here

private def gate (a b : ℤ) : ℝ := ((if a-b=0 then 1 else 0 : ℤ) : ℝ)

private theorem gate_fin (a b : Fin m) : gate a.val b.val = if a=b then 1 else 0 := by
  by_cases h : a=b <;> simp [gate,sub_eq_zero,h,Fin.ext_iff.symm]

private theorem pack_prefix (s : Layout n) (w : Tensor (Data s))
    (v : Tensor (ShiftEnclosure.Data s.rowShift.shift)) (i : Fin (ShapeValues.shiftWidth s.rowShift.shift)) :
    let width := ShapeValues.shiftWidth s.rowShift.shift
    let total := width+1+s.rowShift.shift.chart.parameters
    let j : Fin total := i.castLE (by omega)
    ((pack s).eval (.cons v (.cons w .nil))).get .here (vecCoord j) = v (vecCoord i) := by
  intro width total j
  let coeff : Tensor (Vec (1+s.rowShift.shift.chart.parameters)) := fun u =>
    ∑ a : Coord [baseWidth s+1+s.rowShift.shift.chart.parameters],
      gate (a 0).val ((baseWidth s : ℤ)+(u 0).val) * (w a).re
  let left : Tensor (Vec total) := fun u => ∑ a : Coord [width], gate (a 0).val (u 0).val * v a
  let right : Tensor (Vec total) := fun u => ∑ a : Coord [1+s.rowShift.shift.chart.parameters],
    gate (u 0).val ((width : ℤ)+(a 0).val) * coeff a
  change (∑ a : Coord [total], ∑ b : Coord [total],
    (left a+right b) * gate j.val (a 0).val * gate j.val (b 0).val) = _
  simp_rw [sumVector]
  change (∑ a : Fin total, ∑ b : Fin total,
    (left (vecCoord a)+right (vecCoord b)) * gate j.val a.val * gate j.val b.val) = _
  simp only [gate_fin,mul_ite,mul_zero,mul_one,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  have l : left (vecCoord j) = v (vecCoord i) := by
    exact (sum_delta_vector v i.val).trans (dite_eq_left i.isLt)
  have r : right (vecCoord j) = 0 := by
    apply Finset.sum_eq_zero
    intro a _
    have bound : i.val < width := i.isLt
    have ne : (i.val : ℤ) - ((width : ℤ)+(a 0).val) ≠ 0 := by omega
    change gate i.val ((width : ℤ)+(a 0).val) * coeff a = 0
    simp [gate,ne]
  rw [l,r,add_zero]

/-- Repacking the new frequencies preserves every coordinate of the original
shift table, including the parameter projection and the reference field. -/
theorem shift_eq (s : Layout n) (w : Tensor (Data s)) :
    ShapeValues.shiftData s.rowShift.shift (shapeData s w) = RowActuators.shiftTable s (baseData s w) := by
  let v := RowActuators.shiftTable s (baseData s w)
  have pack_eq : shapeData s w = ((pack s).eval (.cons v (.cons w .nil))).get .here := by
    unfold shapeData shapeInput shiftInput
    simp only [TensorMap.pipeMaps_eval,TensorMap.pairMaps_eval]
    rfl
  funext u
  let i : Fin (ShapeValues.shiftWidth s.rowShift.shift) := u 0
  have eta : vecCoord i = u := by funext a; exact Fin.cases rfl (fun j => Fin.elim0 j) a
  rw [← eta,pack_eq]
  change (ShiftEnclosure.slice (.here : Slot [ShapeValues.Data s.rowShift.shift] _) 0).eval
    (.cons (((pack s).eval (.cons v (.cons w .nil))).get .here) .nil) (vecCoord i) = v (vecCoord i)
  let width := ShapeValues.shiftWidth s.rowShift.shift
  let total := width + 1 + s.rowShift.shift.chart.parameters
  have fits : 0+width ≤ total := by dsimp [total]; omega
  erw [ShiftEnclosure.slice_eval _ _ 0 fits i]
  let index : Fin total := ⟨0+i.val,by have := i.isLt; omega⟩
  have index_eq : index = i.castLE (by omega) := Fin.ext (Nat.zero_add _)
  change (((pack s).eval (.cons v (.cons w .nil))).get .here) (vecCoord index) = v (vecCoord i)
  rw [index_eq]
  exact pack_prefix s w v i

attribute [local irreducible] Region.Mem

private theorem shapeArgs_eval (s : Layout n) (w : Tensor (Data s)) (ε r z v q σ y h) :
    let xs : Tuple Tensor (Tests s) := .cons ε (.cons r (.cons z (.cons v (.cons q (.cons σ (.cons y (.cons h .nil)))))))
    let ys : Tuple Tensor (ShapeValues.Tests s.rowShift.shift) := .cons ε (.cons q (.cons σ (.cons y (.cons h .nil))))
    (shapeArgs s).eval (.cons w xs) = .cons (shapeData s w) ys := by
  intro xs ys
  rw [shapeArgs,TensorMap.pairMaps_eval,TensorMap.pipeMaps_eval]
  change ((shapeInput s).eval (.cons w .nil)).append ys = _
  unfold shapeData
  cases (shapeInput s).eval (.cons w .nil) with
  | cons output tail => cases tail; rfl

private theorem joint_checks (s : Layout n) (w : Tensor (Data s)) (ε r z v q σ y h) :
    let xs : Tuple Tensor (Tests s) := .cons ε (.cons r (.cons z (.cons v (.cons q (.cons σ (.cons y (.cons h .nil)))))))
    let ys : Tuple Tensor (ShapeValues.Tests s.rowShift.shift) := .cons ε (.cons q (.cons σ (.cons y (.cons h .nil))))
    (certificate s).conclusion.Mem w xs ↔
      (RowActuators.certificate s).conclusion.Mem (baseData s w) xs ∧
      (⟨[[]],(ShapeValues.projectedArgs s.rowShift.shift).pipeMaps (ShapeValues.frequency s.rowShift.shift)⟩ :
        Region (ShapeValues.Data s.rowShift.shift) (ShapeValues.Tests s.rowShift.shift)).Mem (shapeData s w) ys := by
  dsimp only
  simp only [certificate,Region.inter_mem]
  apply and_congr
  · unfold Region.Mem
    rw [TensorMap.pipeMaps_eval]
    rfl
  · unfold Region.Mem
    rw [TensorMap.pipeMaps_eval,shapeArgs_eval]

def baseWitness (s : Layout n) (w : (certificate s).witness) : (RowActuators.certificate s).witness := by
  refine ⟨baseData s w.val,?_⟩
  intro xs hp
  cases xs with | cons ε xs =>
  cases xs with | cons r xs =>
  cases xs with | cons z xs =>
  cases xs with | cons v xs =>
  cases xs with | cons q xs =>
  cases xs with | cons σ xs =>
  cases xs with | cons y xs =>
  cases xs with | cons h xs =>
  cases xs
  apply ((joint_checks s w.val ε r z v q σ y h).mp (w.property _ ?_)).1
  unfold Region.Mem at hp ⊢
  exact hp

private theorem shape_pass (t : ShiftEnclosure.Layout) (v : Tensor (ShapeValues.Data t))
    (orig : (ShiftEnclosure.certificate t).witness) (same : ShapeValues.shiftData t v = orig.val)
    (ε : Tensor R0) (q σ y h) (positive : ∀ u, 0 < ε u)
    (freq : (⟨[[]],(ShapeValues.projectedArgs t).pipeMaps (ShapeValues.frequency t)⟩ :
      Region (ShapeValues.Data t) (ShapeValues.Tests t)).Mem v (.cons ε (.cons q (.cons σ (.cons y (.cons h .nil)))))) :
    (ShapeValues.certificate t).conclusion.Mem v (.cons ε (.cons q (.cons σ (.cons y (.cons h .nil))))) := by
  let ys : Tuple Tensor (ShiftEnclosure.Tests t) := .cons ε (.cons q (.cons σ (.cons y (.cons h .nil))))
  have hp : (ShiftEnclosure.certificate t).premise.Mem orig.val ys := by
    unfold Region.Mem
    exact ⟨positive,trivial⟩
  apply (checks t v ε q σ y h).2
  refine ⟨?_,?_⟩
  · rw [same]
    exact orig.property ys hp
  · unfold Region.Mem at freq
    have projected : (ShapeValues.projectedArgs t).eval (.cons v ys) =
        .cons v ((ShiftEnclosure.projectSeed t).eval (.cons (ShapeValues.shiftData t v) (.cons q .nil))) := by
      unfold ShapeValues.projectedArgs
      rw [TensorMap.pairMaps_eval,TensorMap.pipeMaps_eval]
      rfl
    change allPositive [[]] (((ShapeValues.projectedArgs t).pipeMaps (ShapeValues.frequency t)).eval (.cons v ys)) at freq
    rw [TensorMap.pipeMaps_eval,projected] at freq
    exact freq

def shapeWitness (s : Layout n) (w : (certificate s).witness) :
    (ShapeValues.certificate s.rowShift.shift).witness := by
  refine ⟨shapeData s w.val,?_⟩
  intro xs hp
  cases xs with | cons ε xs =>
  cases xs with | cons q xs =>
  cases xs with | cons σ xs =>
  cases xs with | cons y xs =>
  cases xs with | cons h xs =>
  cases xs
  let t := s.rowShift.shift
  let orig := RowShift.shiftWitness s.rowShift (RowActuators.rowShiftWitness s (baseWitness s w))
  have table : orig.val = RowActuators.shiftTable s (baseData s w.val) := by
    dsimp only [orig,RowShift.shiftWitness,RowActuators.rowShiftWitness,RowInstance.rowShiftWitness,
      RowActuators.rowInstanceWitness,baseWitness,RowActuators.shiftTable]
  refine shape_pass t (shapeData s w.val) orig ((shift_eq s w.val).trans table.symm) ε q σ y h ?_ ?_
  · unfold Region.Mem at hp
    exact hp.1
  · apply ((joint_checks s w.val ε (fun _ => 0) (fun _ => 0) (fun _ => 0) q σ y h).mp (w.property _ ?_)).2
    unfold Region.Mem at hp ⊢
    exact hp

def decodedData (s : Layout n) (w : Tensor (Data s)) (reps : Finset (ℤ × ℤ))
    (D : CellLayerData s.rowShift.shift.chart.parameters C nE nM) (count : D.mesh.count = n)
    (F : GivenShapeEntry s.rowShift.shift.chart.parameters) :=
  RowActuators.partialData s (baseData s w) (ShapeValues.withShapeValues s.rowShift.shift (shapeData s w) reps D) count F

end
end AlpogeBuckmaster.Translation.ShapeCandidate
