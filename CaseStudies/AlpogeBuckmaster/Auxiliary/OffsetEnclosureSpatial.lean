import Certificate.OffsetEnclosureSpatial
import Auxiliary.OffsetSum
import Auxiliary.DefectFields
import Auxiliary.ShiftMesh

namespace AlpogeBuckmaster.Translation.OffsetEnclosure
open NumericalCertificates RealNode DefectFields
open InstantiationCandidate (Layout)
open private addSpatial movingCentre movingTangent spatialWeight sumSpatial from Certificate.OffsetEnclosureSpatial
open private gate gate_eq from Auxiliary.StiffNorm
open private sumCubes tripleCoord from Auxiliary.OffsetSum
noncomputable section

private theorem mat_eta (u : Coord [3,3]) : pairCoord (u 0) (u 1) = u := by
  funext i
  exact Fin.cases rfl (fun j => Fin.cases rfl (fun j => Fin.elim0 j) j) i

private theorem hess_eta (u : Coord [3,3,3]) : tripleCoord (u 0) (u 1) (u 2) = u := by
  funext i
  exact Fin.cases rfl (fun j => Fin.cases rfl (fun j => Fin.cases rfl (fun j => Fin.elim0 j) j) j) i

set_option maxHeartbeats 650000 in
private theorem addSpatial_jac (J K : Tensor J3) (H L : Tensor H3) (z : ℝ) (u : Coord [3,3]) :
    (addSpatial.eval (.cons J (.cons H (.cons K (.cons L (.cons (fun _ => z) .nil)))))).get .here u = J u + z * K u := by
  change (∑ a : Coord [3,3], ∑ b : Coord [3,3], ∑ _ : Coord [],
    (J a + z*K b) * gate (u 0) (a 0) * gate (u 1) (a 1) * gate (u 0) (b 0) * gate (u 1) (b 1)) = _
  simp_rw [sumMatrix]
  simp only [Coord, List.length_nil, Finset.univ_unique, Finset.sum_singleton]
  change (∑ i : Fin 3, ∑ j : Fin 3, ∑ l : Fin 3, ∑ k : Fin 3,
    (J (pairCoord i j) + z*K (pairCoord l k)) * gate (u 0) i * gate (u 1) j *
      gate (u 0) l * gate (u 1) k) = _
  simp only [gate_eq, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, mat_eta]

set_option maxHeartbeats 650000 in
private theorem addSpatial_hess (J K : Tensor J3) (H L : Tensor H3) (z : ℝ) (u : Coord [3,3,3]) :
    (addSpatial.eval (.cons J (.cons H (.cons K (.cons L (.cons (fun _ => z) .nil)))))).get (.next .here) u =
      H u + z * L u := by
  change (∑ a : Coord [3,3,3], ∑ b : Coord [3,3,3], ∑ _ : Coord [],
    (H a + z*L b) * gate (u 0) (a 0) * gate (u 1) (a 1) * gate (u 2) (a 2) *
      gate (u 0) (b 0) * gate (u 1) (b 1) * gate (u 2) (b 2)) = _
  simp_rw [sumCubes]
  simp only [Coord, List.length_nil, Finset.univ_unique, Finset.sum_singleton]
  change (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, ∑ m : Fin 3, ∑ n : Fin 3,
    (H (tripleCoord i j k) + z*L (tripleCoord l m n)) * gate (u 0) i * gate (u 1) j * gate (u 2) k *
      gate (u 0) l * gate (u 1) m * gate (u 2) n) = _
  simp only [gate_eq, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, hess_eta]

theorem addSpatial_eval (J K : Tensor J3) (H L : Tensor H3) (z : ℝ) :
    addSpatial.eval (.cons J (.cons H (.cons K (.cons L (.cons (fun _ => z) .nil))))) =
      .cons (fun u => J u + z*K u) (.cons (fun u => H u + z*L u) .nil) := by
  let a := addSpatial.eval (.cons J (.cons H (.cons K (.cons L (.cons (fun _ => z) .nil)))))
  have eta : a = .cons (a.get .here) (.cons (a.get (.next .here)) .nil) := by
    cases a with | cons _ rest => cases rest with | cons _ tail => cases tail; rfl
  change a = _
  rw [eta]
  exact congrArg₂ (fun g h => Tuple.cons g (.cons h .nil))
    (funext (addSpatial_jac J K H L z)) (funext (addSpatial_hess J K H L z))

private theorem spatialPair_eta (a : Tuple Tensor [J3,H3]) :
    a = .cons (a.get .here) (.cons (a.get (.next .here)) .nil) := by
  cases a with | cons _ rest => cases rest with | cons _ tail => cases tail; rfl

private theorem spatialWeight_eval (s : Layout n) (w : Tensor (Family s))
    (q : Fin (count s) → ℝ) (t : Tensor R0) (y : Tensor V3) (i : Fin (count s)) :
    (spatialWeight s i).eval (.cons w (.cons (fun u => q (u 0)) (.cons t (.cons y .nil)))) =
      .cons (fun _ => q i) .nil := by
  let x : Tuple Tensor (Family s :: Query s) := .cons w (.cons (fun u => q (u 0)) (.cons t (.cons y .nil)))
  change Tuple.cons ((ShiftEnclosure.readAt (.next .here) i.val).eval x) .nil = _
  congr 1
  funext u
  rw [ShiftEnclosure.readAt_eval]
  simp [ShiftEnclosure.packedEntry, x, Tuple.get, i.isLt, vecCoord]

private theorem add_new_term (a b c : ℝ) : (a+b)+c = a+(c+b) := by rw [add_assoc, add_comm b c]

set_option maxHeartbeats 900000 in
theorem sumSpatial_eval (s : Layout n) (w : Tensor (Family s))
    (q : Fin (count s) → ℝ) (t : Tensor R0) (y : Tensor V3) (indices : List (Fin (count s))) :
    let x : Tuple Tensor (Family s :: Query s) := .cons w (.cons (fun u => q (u 0)) (.cons t (.cons y .nil)))
    let c := (movingCentre s).eval x
    let a := fun i => (movingTangent s i).eval x
    (sumSpatial s indices).eval x = .cons
      (fun u => c.get .here u + (indices.map fun i => q i * (a i).get .here u).sum)
      (.cons (fun u => c.get (.next .here) u + (indices.map fun i => q i * (a i).get (.next .here) u).sum) .nil) := by
  intro x c a
  induction indices with
  | nil =>
    change c = _
    simp only [List.map_nil, List.sum_nil, add_zero]
    exact spatialPair_eta c
  | cons i rest ih =>
    unfold sumSpatial
    rw [TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval, TensorMap.pairMaps_eval, ih]
    rw [show (spatialWeight s i).eval x = _ from spatialWeight_eval s w q t y i]
    rw [spatialPair_eta ((movingTangent s i).eval x)]
    erw [addSpatial_eval]
    simp only [List.map_cons, List.sum_cons]
    exact congrArg₂ (fun g h => Tuple.cons g (.cons h .nil))
      (funext fun _ => add_new_term _ _ _) (funext fun _ => add_new_term _ _ _)

end
end AlpogeBuckmaster.Translation.OffsetEnclosure
