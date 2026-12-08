import Translation.AdjointDefectNativeFamily
import Translation.AdjointDefectNativePrefix
import Translation.AdjointDefectCylSecants

namespace AlpogeBuckmaster.Translation.InstanceData.Reduction.Native

open NumericalCertificates RealNode Breakdown AdjointDefectEnclosure
open PotentialEvaluation (cylindricalField)
open ShiftEnclosure (vectorTensor)
open private fold_mem from Translation.AdjointDefectEnergyBundle
open private one from Translation.AppendBlock

noncomputable section

abbrev PinLipTests := [R0,R0,Vec 3,Vec 3]

private def absScalar : TensorMap [R0] [R0] :=
  tensorMap [a] =>
    letTensor l : R0 := ∑ᵀ over [a] => |a|;
    yieldTensors [l]

private def pinLipArgs (view : TensorMap [P] [Q]) (cap : TensorMap [P] [R0]) :
    TensorMap (P :: PinLipTests) (PairQuery Q) :=
  let data : TensorMap (P :: PinLipTests) [P] := tensorMap [w,_ε,_σ,_x,_y] => yieldTensors [w]
  let points : TensorMap (P :: PinLipTests) [R0,Vec 3,Vec 3] := tensorMap [_w,_ε,σ,x,y] => yieldTensors [σ,x,y]
  let slack : TensorMap (P :: PinLipTests) [R0] := tensorMap [_w,ε,_σ,_x,_y] => yieldTensors [ε]
  let bound := (data.pipeMaps cap).pipeMaps absScalar
  ((data.pipeMaps view).pairMaps points).pairMaps (bound.pairMaps slack)

def pinLipBound (cap : TensorMap [P] [R0]) (w : Tensor P) : NNReal :=
  ⟨|read cap w (fun i => Fin.elim0 i)|,abs_nonneg _⟩

private def pinLipRow (s : Reduction.Layout n width c e m) (a : Sources s P)
    (cap : Fin (parameters s) → TensorMap [P] [R0]) (l : Fin (parameters s)) : Region P PinLipTests :=
  let p := LinkedPotentials.potentialLayout s.base.base
  ⟨[[]],(pinLipArgs (linkedPrefix s a) (cap l)).pipeMaps
    (pointLipschitz (cylindricalField (PotentialEntry.cylindrical p l) ProfileKey.azimuthOrder))⟩

private def pinLipChecks (s : Reduction.Layout n width c e m) (a : Sources s P)
    (cap : Fin (parameters s) → TensorMap [P] [R0]) : List (Region P PinLipTests) :=
  if (LinkedPotentials.potentialLayout s.base.base).active.Nonempty then
    (List.finRange (parameters s)).map (pinLipRow s a cap)
  else []

/-- All pin Lipschitz comparisons refer to the same cylindrical fields that
appear in the native pin matrix remainder. -/
def nativePinLipschitz (s : Reduction.Layout n width c e m) (a : Sources s P)
    (cap : Fin (parameters s) → TensorMap [P] [R0]) : Certificate P PinLipTests :=
  ⟨⟨[[]],.ret (.cons (.next .here) .nil)⟩,
    (pinLipChecks s a cap).foldr Region.inter ⟨[], .ret .nil⟩⟩

set_option maxHeartbeats 950000 in
private theorem pinLipArgs_eval (view : TensorMap [P] [Q]) (cap : TensorMap [P] [R0])
    (w : Tensor P) (σ : ℝ) (x y : Space) (ε : ℝ) :
    (pinLipArgs view cap).eval (.cons w (.cons (fun _ => ε) (.cons (fun _ => σ)
      (.cons (vectorTensor x) (.cons (vectorTensor y) .nil))))) =
      pairArgs (read view w) σ x y (pinLipBound cap w) ε := by
  simp only [pinLipArgs, TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval]
  change ((view.eval (.cons w .nil)).append (.cons (a := R0) (fun _ => σ) (.cons (vectorTensor x)
    (.cons (vectorTensor y) .nil)))).append ((absScalar.eval (cap.eval (.cons w .nil))).append
      (.cons (a := R0) (fun _ => ε) .nil)) = _
  rw [one (view.eval (.cons w .nil)), one (cap.eval (.cons w .nil))]
  have h : absScalar.eval (.cons (read cap w) .nil) = .cons (fun _ => |read cap w (fun i => Fin.elim0 i)|) .nil := by
    change Tuple.cons (F := Tensor) (a := R0) (fun _ => ∑ o : Coord [], Real.sqrt ((read cap w o)^2)) .nil = _
    have empty (u : Coord []) : u = (fun i => Fin.elim0 i) := funext fun i => Fin.elim0 i
    simp only [Real.sqrt_sq_eq_abs, empty, Finset.sum_const, Finset.card_univ]
    simp [Coord]
  erw [h]
  rfl

attribute [local irreducible] pointLipschitz cylindricalField

set_option maxHeartbeats 950000 in
theorem nativePinLipschitz_pass (s : Reduction.Layout n width c e m) (a : Sources s P)
    (cap : Fin (parameters s) → TensorMap [P] [R0]) (w : (nativePinLipschitz s a cap).witness)
    (active : (LinkedPotentials.potentialLayout s.base.base).active.Nonempty)
    (l : Fin (parameters s)) (σ : ℝ) (x y : Space) (ε : ℝ) (hε : 0 < ε) :
    let p := LinkedPotentials.potentialLayout s.base.base
    0 < ((pointLipschitz (cylindricalField (PotentialEntry.cylindrical p l) ProfileKey.azimuthOrder)).eval
      (pairArgs (read (linkedPrefix s a) w.val) σ x y (pinLipBound (cap l) w.val) ε)).get .here (fun i => Fin.elim0 i) := by
  intro p
  let q : Tuple Tensor PinLipTests := .cons (fun _ => ε) (.cons (fun _ => σ)
    (.cons (vectorTensor x) (.cons (vectorTensor y) .nil)))
  have premise : (nativePinLipschitz s a cap).premise.Mem w.val q := ⟨fun _ => hε,trivial⟩
  have mem : pinLipRow s a cap l ∈ pinLipChecks s a cap := by
    simp only [pinLipChecks, ite_eq_left active]
    exact List.mem_map.mpr ⟨l,List.mem_finRange l,rfl⟩
  have tested : (pinLipRow s a cap l).Mem w.val q :=
    fold_mem _ _ _ _ (w.property q premise) _ mem
  let f := pointLipschitz (cylindricalField (PotentialEntry.cylindrical p l) ProfileKey.azimuthOrder)
  let args := pairArgs (read (linkedPrefix s a) w.val) σ x y (pinLipBound (cap l) w.val) ε
  have eq : (pinLipRow s a cap l).residuals.eval (.cons w.val q) = f.eval args :=
    (TensorMap.pipeMaps_eval (pinLipArgs (linkedPrefix s a) (cap l)) f _).trans
      (congrArg f.eval (pinLipArgs_eval (linkedPrefix s a) (cap l) w.val σ x y ε))
  have pos : allPositive [[]] ((pinLipRow s a cap l).residuals.eval (.cons w.val q)) := tested
  rw [eq,one (f.eval args)] at pos
  exact pos.1 _

end
end AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
