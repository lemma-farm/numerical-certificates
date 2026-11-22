import Auxiliary.ShiftFrame
import Auxiliary.ShiftScalars
import Auxiliary.ParameterDomain

namespace AlpogeBuckmaster.Translation.ShiftEnclosure
open NumericalCertificates RealNode
noncomputable section

abbrev adjoints (s : Layout) := Finset.univ.filter (fun j => s.adjoint j = true)

private theorem flagAt (s : Layout) (j : Fin s.chart.parameters) :
    adjointFlags s (vecCoord j) = (if j ∈ adjoints s then 1 else 0 : ℤ) := by
  simp [adjointFlags_eval,adjoints]

private def sectionVec (s : Layout) (w : Tensor (Data s)) (offset : ℕ) : Tensor (Vec s.chart.parameters) :=
  (slice (.here : Slot [Data s] _) offset).eval (.cons w .nil)

private theorem vec_repr (v : Tensor (Vec k)) (i : Coord [k]) : v (vecCoord (i 0)) = v i := by
  congr 1
  funext a
  exact Fin.cases rfl (fun b => Fin.elim0 b) a

private theorem section_repr (s : Layout) (w : Tensor (Data s)) (offset : ℕ)
    (fits : offset + s.chart.parameters ≤ (Data s).shape.head!) (u : Coord [s.chart.parameters]) :
    sectionVec s w offset u = packedEntry w offset (u 0).val := by
  rw [← vec_repr (sectionVec s w offset) u]
  exact slice_packedEntry (.here : Slot [Data s] _) (.cons w .nil) offset fits (u 0)

private theorem radius_fits (s : Layout) : offRadius s + s.chart.parameters ≤ (Data s).shape.head! := by
  change _ ≤ (offRadius s + s.chart.parameters) + _ + 1 + _ + _ + _ + _
  omega

private theorem scale_fits (s : Layout) : offScale s + s.chart.parameters ≤ (Data s).shape.head! := by
  change _ ≤ (offScale s + s.chart.parameters) + 1 + _ + _ + _ + _
  omega

private def gate (i j : Fin k) : ℝ := ((if (i.val : ℤ)-j.val=0 then 1 else 0 : ℤ) : ℝ)

private theorem gate_eq (i j : Fin k) : gate i j = if i=j then 1 else 0 := by
  by_cases e : i=j <;> simp [gate,sub_eq_zero,e,Fin.ext_iff.symm]

private theorem signs_of_mesh (s : Layout) (w : Tensor (Data s))
    (pass : ∀ ε : ℝ, 0 < ε → (meshChecks s).Mem w (meshTest s ε)) :
    (∀ i ∈ adjoints s, 0 ≤ packedEntry w (offRadius s) i.val) ∧
      ∀ i : Fin s.chart.parameters, packedEntry w (offScale s) i.val ≠ 0 := by
  let radii := sectionVec s w (offRadius s)
  let scales := sectionVec s w (offScale s)
  constructor
  · intro i hi
    have ha : s.adjoint i = true := (Finset.mem_filter.mp hi).2
    apply (nonnegative_iff_positive_slack _).2
    intro ε he
    have h := (pass ε he).2.2.2.2.2.1 (vecCoord i)
    change 0 < ∑ a : Coord [_], ∑ v : Coord [_], ∑ _ : Coord [],
      (((adjointFlags s a : ℤ) : ℝ)*radii v+ε)*gate i (a 0)*gate i (v 0) at h
    simp_rw [sumVector] at h
    change 0 < ∑ a : Fin s.chart.parameters, ∑ v : Fin s.chart.parameters, ∑ _ : Coord [],
      (((adjointFlags s (vecCoord a) : ℤ) : ℝ)*radii (vecCoord v)+ε)*gate i a*gate i v at h
    simp [Coord, gate_eq, mul_ite, Finset.sum_ite_irrel, adjointFlags_eval, ha] at h
    have value : radii (vecCoord i) = packedEntry w (offRadius s) i.val := section_repr s w _ (radius_fits s) _
    rwa [value] at h
  · intro i
    have h := (pass 1 zero_lt_one).2.2.2.2.2.2.1 (vecCoord i)
    change 0 < ∑ v : Coord [_], (scales v)^2 * gate i (v 0) at h
    rw [sumVector] at h
    change 0 < ∑ j : Fin s.chart.parameters, (scales (vecCoord j))^2 * gate i j at h
    simp only [gate_eq, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h
    intro hz
    have hs : scales (vecCoord i) = 0 := (section_repr s w _ (scale_fits s) (vecCoord i)).trans hz
    simp [hs] at h

attribute [local irreducible] Region.Mem certificate

theorem parameter_signs (s : Layout) (w : (certificate s).witness) :
    (∀ i ∈ adjoints s, 0 ≤ packedEntry w.val (offRadius s) i.val) ∧
      ∀ i : Fin s.chart.parameters, packedEntry w.val (offScale s) i.val ≠ 0 :=
  signs_of_mesh s w.val (mesh_of_witness s w.val w.property)

/-- The actual seed map of a passing shift witness covers exactly its closed
box and weighted ball, including a zero stiff radius. -/
theorem range_projectSeed (s : Layout) (w : (certificate s).witness) :
    Set.range (fun (z : Fin s.chart.parameters → ℝ) i =>
      ((projectSeed s).eval (.cons w.val (.cons (fun u => z (u 0)) .nil))).get .here (vecCoord i)) =
      Parameters.domain (adjoints s) (fun i => packedEntry w.val (offRadius s) i.val)
        (fun i => packedEntry w.val (offScale s) i.val) (packedEntry w.val 0 ScalarField.stiffRadius.column) := by
  obtain ⟨hr,hs⟩ := parameter_signs s w
  rw [← Parameters.range_project _ _ _ (stiffRadius_nonneg s w) hr (fun i _ => hs i)]
  apply congrArg Set.range
  funext z i
  rw [projectSeed,pipeMaps,TensorMap.pipeMaps_eval]
  let b := packedEntry w.val 0 ScalarField.stiffRadius.column
  let args : Tuple Tensor [Data s,Vec s.chart.parameters] := Tuple.cons w.val (.cons (fun u : Coord [s.chart.parameters] => z (u 0)) .nil)
  let bound := (readAt (.here : Slot [Data s,Vec s.chart.parameters] _) ScalarField.stiffRadius.column).eval args
  have hb : bound = fun _ => b := funext (readAt_eval _ _ args)
  have ha : adjointFlags s = fun u => (if u 0 ∈ adjoints s then 1 else 0 : ℤ) := by
    funext u
    have eu : vecCoord (u 0) = u := by funext a; exact Fin.cases rfl (fun b => Fin.elim0 b) a
    calc
      adjointFlags s u = adjointFlags s (vecCoord (u 0)) := congrArg (adjointFlags s) eu.symm
      _ = _ := flagAt s (u 0)
  have hargs : Tuple.cons (adjointFlags s) (.cons (sectionVec s w.val (offRadius s))
      (.cons (sectionVec s w.val (offScale s)) (.cons bound (.cons (fun u : Coord [s.chart.parameters] => z (u 0)) .nil)))) =
      Parameters.arguments (adjoints s) (fun j => packedEntry w.val (offRadius s) j.val)
        (fun j => packedEntry w.val (offScale s) j.val) b z := by
    rw [hb,ha,funext (section_repr s w.val _ (radius_fits s)),funext (section_repr s w.val _ (scale_fits s))]
    rfl
  exact congrArg (fun env => ((Parameters.project s.chart.parameters).eval env).get .here (vecCoord i)) hargs

end
end AlpogeBuckmaster.Translation.ShiftEnclosure
