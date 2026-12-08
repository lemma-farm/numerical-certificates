import Auxiliary.AdjointEnclosureData
import Auxiliary.AdjointEnclosureField
import Auxiliary.AdjointEnclosureChecks
import Auxiliary.AdjointEnclosureRadial

namespace AlpogeBuckmaster.Translation.AdjointEnclosure
open NumericalCertificates RealNode Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape
open CertReduction MeasureTheory
open private one from Translation.AppendBlock
open private knot_fits from Auxiliary.ShiftMesh
noncomputable section

def knotData (s : Layout n) (w : Tensor (Data s)) : Tensor (Vec (knotsCount s)) :=
  (ShiftEnclosure.slice (.here : Slot [ShiftEnclosure.Data (shift s)] _) (ShiftEnclosure.offKnot (shift s))).eval
    (.cons (shiftTable s w) .nil)

def heightData (s : Layout n) (w : Tensor (Data s)) (i : Fin (count s)) : Tensor (Vec (knotsCount s)) :=
  (ShiftEnclosure.slice (.here : Slot [Block s] _) (heightOffset s i)).eval (.cons (blockData s w) .nil)

def adjointAt (s : Layout n) (w : Tensor (Data s)) (i : Fin (count s)) : ℝ → Space → Space :=
  let Z := AdjointCandidate.decodeAdjoint s.base (baseData s w)
  shapeInfoField Z.params (Z.field i)

private theorem adjointValue_eval (s : Layout n) (w : Tensor (Data s)) (i : Fin (count s))
    (agree : ProfileField.AgreesWithPaper (adjoints s).chart ((adjoints s).members i)
      (AdjointShape.fieldData (adjoints s) (AdjointCandidate.adjointData s.base (baseData s w)) i))
    (ε σ : ℝ) (y : Space) :
    (adjointValue s i).eval (sampled s w ε σ y) =
      .cons (ShiftEnclosure.vectorTensor (adjointAt s w i σ y)) .nil := by
  rw [one ((adjointValue s i).eval (sampled s w ε σ y))]
  congr 1
  funext u
  let j : Fin 3 := u 0
  have eta : vecCoord j = u := by
    funext a
    exact Fin.cases rfl (fun b => Fin.elim0 b) a
  rw [← eta, adjointValue, TensorMap.pipeMaps_eval]
  exact adjoint_evaluate (adjoints s) _ i agree σ y j

private theorem radialArgs_eval (s : Layout n) (w : Tensor (Data s)) (i : Fin (count s))
    (ε σ : ℝ) (y v : Space) :
    (radialArgs s i).eval (.cons (ShiftEnclosure.vectorTensor v) (sampled s w ε σ y)) =
      radialTestArgs (knotData s w) (heightData s w i) ((quadraticNumbers s w).sizeNum i)
        (adjointL2 s w (vecCoord i)) y v ε := by
  let entry (t : Tensor (Vec (count s))) :=
    (ShiftEnclosure.readAt (.here : Slot [Vec (count s)] _) i.val).eval (.cons t .nil)
  have hentry (t : Tensor (Vec (count s))) : entry t = fun _ => t (vecCoord i) := by
    funext o
    rw [show entry t o = ShiftEnclosure.packedEntry t 0 i.val from ShiftEnclosure.readAt_eval _ _ _ _]
    simp [ShiftEnclosure.packedEntry, i.isLt]
  change Tuple.cons (knotData s w) (.cons (heightData s w i) (.cons (entry (sizes s w))
    (.cons (entry (adjointL2 s w)) (.cons (ShiftEnclosure.vectorTensor y)
      (.cons (ShiftEnclosure.vectorTensor v) (.cons (a := R0) (fun _ => ε) .nil)))))) = _
  rw [hentry,hentry]
  rfl

attribute [local irreducible] Region.Mem

set_option maxHeartbeats 1000000 in
theorem extra_checks (s : Layout n) (w : (certificate s).witness) (ε σ : ℝ) (y : Space) (he : 0 < ε) :
    (quadraticCheck s).Mem w.val (testArgs s ε σ y) ∧
    (radialRows s ((List.finRange (count s)).filter (shift s).adjoint)).Mem w.val (testArgs s ε σ y) := by
  have premise : (certificate s).premise.Mem w.val (testArgs s ε σ y) := by
    unfold Region.Mem
    change (∀ _ : Coord [], 0 < ε) ∧ True
    exact ⟨fun _ => he, trivial⟩
  have pass := w.property _ premise
  simp only [certificate,enclosureChecks,Region.inter_mem] at pass
  exact pass.2

private theorem row_of_list (s : Layout n) (w : Tensor (Data s)) (xs : Tuple Tensor (Tests s))
    (is : List (Fin (count s))) (i : Fin (count s)) (hi : i ∈ is) (h : (radialRows s is).Mem w xs) :
    (row s i).Mem w xs := by
  induction is with
  | nil => contradiction
  | cons j rest ih =>
    have pass : (row s j).Mem w xs ∧ (radialRows s rest).Mem w xs := (Region.inter_mem _ _ _ _).mp h
    rcases List.mem_cons.mp hi with rfl | hr
    · exact pass.1
    · exact ih hr pass.2

private theorem row_pass (s : Layout n) (w : (certificate s).witness) (i : Fin (count s))
    (hi : i ∈ AdjointShape.activeSet (adjoints s))
    (agree : ProfileField.AgreesWithPaper (adjoints s).chart ((adjoints s).members i)
      (AdjointShape.fieldData (adjoints s) (AdjointCandidate.adjointData s.base (baseData s w.val)) i))
    (ε σ : ℝ) (y : Space) (he : 0 < ε) :
    allPositive [[knotsCount s],[],[],[],[]] ((radialChecks (shift s).shells (power s i)).eval
      (radialTestArgs (knotData s w.val) (heightData s w.val i) ((quadraticNumbers s w.val).sizeNum i)
        (adjointL2 s w.val (vecCoord i)) y (adjointAt s w.val i σ y) ε)) := by
  have active : (shift s).adjoint i = true := (Finset.mem_filter.mp hi).2
  have pass := row_of_list s w.val _ _ i (by simp [active]) (extra_checks s w ε σ y he).2
  unfold row Region.Mem at pass
  simp only [TensorMap.pipeMaps_eval,TensorMap.pairMaps_eval,sample_eval,
    adjointValue_eval s w.val i agree] at pass
  change allPositive [[knotsCount s],[],[],[],[]] ((radialChecks (shift s).shells (power s i)).eval
    ((radialArgs s i).eval (.cons (ShiftEnclosure.vectorTensor (adjointAt s w.val i σ y)) (sampled s w.val ε σ y)))) at pass
  rwa [radialArgs_eval] at pass

private theorem knot_geometry (s : Layout n) (w : (certificate s).witness) :
    vectorEntry (knotData s w.val) 0 = 0 ∧
    ∀ j < (shift s).shells + 1, vectorEntry (knotData s w.val) j < vectorEntry (knotData s w.val) (j+1) := by
  let A := AdjointCandidate.constantsWitness s.base (baseWitness s w)
  let B := ShapeCandidate.baseWitness s.base.base (CellConstants.shapeWitness s.base.base A)
  let S := RowShift.shiftWitness s.base.base.rowShift (RowActuators.rowShiftWitness s.base.base B)
  have hS : S.val = shiftTable s w.val := rfl
  obtain ⟨_,h0,ordered,_⟩ := ShiftEnclosure.mesh_geometry (shift s) S.val
    (ShiftEnclosure.mesh_of_witness (shift s) S.val S.property)
  have entry (j : ℕ) (hj : j < knotsCount s) :
      vectorEntry (knotData s w.val) j = ShiftEnclosure.packedEntry S.val (ShiftEnclosure.offKnot (shift s)) j := by
    rw [vectorEntry, dite_eq_left hj, hS]
    exact ShiftEnclosure.slice_packedEntry (.here : Slot [ShiftEnclosure.Data (shift s)] _)
      (.cons (shiftTable s w.val) .nil) _ (knot_fits (shift s)) ⟨j,hj⟩
  refine ⟨(entry 0 (by unfold knotsCount; omega)).trans h0, ?_⟩
  intro j hj
  rw [entry j (by unfold knotsCount; omega), entry (j+1) (by unfold knotsCount; omega)]
  exact ordered j hj

private theorem positive_rows (v : Tuple Tensor [Vec m,R0,R0,R0,R0]) (h : allPositive [[m],[],[],[],[]] v) :
    (∀ j : Fin m, 0 < v.get .here (vecCoord j)) ∧
    (∀ o, 0 < v.get (.next .here) o) ∧ (∀ o, 0 < v.get (.next (.next .here)) o) ∧
    (∀ o, 0 < v.get (.next (.next (.next .here))) o) ∧
    (∀ o, 0 < v.get (.next (.next (.next (.next .here)))) o) := by
  cases v with | cons heights tail =>
  cases tail with | cons mass tail =>
  cases tail with | cons point tail =>
  cases tail with | cons sign tail =>
  cases tail with | cons l2 tail =>
  cases tail
  exact ⟨fun j => h.1 (vecCoord j), h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩

/-- The same enclosure bounds the selected quadratic size and the separate L² size. -/
theorem adjoint_bounds_of_witness (s : Layout n) (w : (certificate s).witness) (i : Fin (count s))
    (hi : i ∈ AdjointShape.activeSet (adjoints s))
    (agree : ProfileField.AgreesWithPaper (adjoints s).chart ((adjoints s).members i)
      (AdjointShape.fieldData (adjoints s) (AdjointCandidate.adjointData s.base (baseData s w.val)) i))
    (σ : ℝ) :
    AdjointSizeBound ((quadraticNumbers s w.val).cubicForm i) (adjointAt s w.val i σ)
      ((quadraticNumbers s w.val).sizeNum i) ∧
    (∫⁻ y, ENNReal.ofReal (‖adjointAt s w.val i σ y‖ ^ 2)) ≤ ENNReal.ofReal ((adjointL2 s w.val (vecCoord i))^2) ∧
    0 ≤ adjointL2 s w.val (vecCoord i) := by
  let K := knotData s w.val
  let H := heightData s w.val i
  let L := (quadraticNumbers s w.val).sizeNum i
  let L2 := adjointL2 s w.val (vecCoord i)
  let f := adjointAt s w.val i σ
  let o : Coord [] := fun j => Fin.elim0 j
  let p := power s i
  obtain ⟨h0,ordered⟩ := knot_geometry s w
  have hp : 2 ≤ p := by dsimp [p,power]; split <;> omega
  have tests (ε : ℝ) (y : Space) (he : 0 < ε) := positive_rows _ (row_pass s w i hi agree ε σ y he)
  have nonnegative (j : ℕ) (hj : j ≤ (shift s).shells+1) : 0 ≤ vectorEntry H j := by
    have hj' : j < knotsCount s := by unfold knotsCount; omega
    rw [vectorEntry, dite_eq_left hj']
    apply (nonnegative_iff_positive_slack _).2
    intro ε he
    have margin := (tests ε 0 he).1 ⟨j,hj'⟩
    rwa [radial_heights_eval] at margin
  have pointwise (y : Space) : ‖f y‖ ≤
      ShiftEnclosure.radialEnvelope ((shift s).shells+1) (vectorEntry K) (vectorEntry H) ‖y‖ := by
    apply sub_nonneg.mp
    apply (nonnegative_iff_positive_slack _).2
    intro ε he
    have margin := (tests ε y he).2.2.1 o
    rwa [radial_pointwise_eval] at margin
  have size := radial_size_bound (shift s).shells p hp K H f L o h0 ordered nonnegative pointwise (by
    apply sub_nonneg.mp
    apply (nonnegative_iff_positive_slack _).2
    intro ε he
    have margin := (tests ε 0 he).2.1 o
    rwa [radial_budget_eval] at margin)
  have l2 := radial_size_bound (shift s).shells 2 le_rfl K H f L2 o h0 ordered nonnegative pointwise (by
    apply sub_nonneg.mp
    apply (nonnegative_iff_positive_slack _).2
    intro ε he
    have margin := (tests ε 0 he).2.2.2.2 o
    rwa [radial_l2_budget_eval] at margin)
  refine ⟨?_, l2, ?_⟩
  · cases flag : s.cubic i <;> simpa [AdjointSizeBound,quadraticNumbers,p,power,flag,f,L] using size
  · apply (nonnegative_iff_positive_slack _).2
    intro ε he
    have margin := (tests ε 0 he).2.2.2.1 o
    rwa [radial_l2_sign_eval] at margin

end
end AlpogeBuckmaster.Translation.AdjointEnclosure
