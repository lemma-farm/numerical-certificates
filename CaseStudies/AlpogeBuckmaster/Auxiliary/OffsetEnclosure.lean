import Batteries.Tactic.OpenPrivate
import Certificate.OffsetEnclosure
import Auxiliary.CellIntegral
import NumericalCertificates.Auxiliary

namespace AlpogeBuckmaster.Translation.OffsetEnclosure
open NumericalCertificates RealNode
open private ballVolume from Certificate.OffsetEnclosure
open private sumPositions lookup from NumericalCertificates.Real
open private withInputs inputRefs liftRefs withBound withVars restrictIndex scalarSlot from NumericalCertificates.DSL
noncomputable section

def scalar (x : ℝ) : Tensor R0 := fun _ => x

def scalarCoord : Coord [] := fun i => Fin.elim0 i

def pairingAt (c : Tensor (CellIntegral.Coeff n)) (t : ℝ)
    (f m : Tensor (Vec 3)) (e ε : ℝ) : ℝ :=
  let p := ((CellIntegral.value n).eval (.cons c (.cons (scalar t) .nil))).get .here
  (pairResidual.eval (.cons f (.cons m (.cons p (.cons (scalar e) (.cons (scalar ε) .nil)))))).get
    .here scalarCoord

def pairingCost (c : Tensor (CellIntegral.Coeff n)) (r target e b ε : ℝ) : ℝ :=
  let a := ((CellIntegral.moment n).eval (.cons c .nil)).get .here
  (pairBudget.eval (.cons (scalar r) (.cons a (.cons (scalar target) (.cons (scalar e)
    (.cons (scalar b) (.cons (scalar ε) .nil))))))).get .here scalarCoord

def tailAt (f : Tensor (Vec 3)) (s r h ε : ℝ) : ℝ :=
  (tailResidual.eval (.cons f (.cons (scalar s) (.cons (scalar r) (.cons (scalar h)
    (.cons (scalar ε) .nil)))))).get .here scalarCoord

def tailCost (r h b ε : ℝ) : Tuple Tensor [R0, R0, R0] :=
  tailBudget.eval (.cons (scalar r) (.cons (scalar h) (.cons (scalar b) (.cons (scalar ε) .nil))))

local macro "expand_offset_map" : tactic =>
  `(tactic| simp only [withInputs, inputRefs, liftRefs, withBound, withVars, scalarSlot,
    TensorMap.eval, Step.eval, selectTensors, Tuple.get, sumPositions, lookup, Expr.eval, scalar])

theorem pairingAt_eval (c : Tensor (CellIntegral.Coeff n)) (t : ℝ)
    (f m : Tensor (Vec 3)) (e ε : ℝ) :
    pairingAt c t f m e ε =
      e - |(∑ i : Fin 3, f (vecCoord i) * m (vecCoord i)) - CellIntegral.poly c t| + ε := by
  have model : ((CellIntegral.value n).eval (.cons c (.cons (scalar t) .nil))).get .here =
      scalar (CellIntegral.poly c t) := funext (CellIntegral.value_eval c t)
  simp only [pairingAt, model]
  unfold pairResidual
  expand_offset_map
  simp only [restrictIndex, indexEq, Expr.fromInteger, HSub.hSub, Sub.sub, Expr.eval, lookup,
    Tuple.get, sumVector]
  simp [Coord, scalar]
  change |(∑ i : Fin 3, ∑ j : Fin 3, if (i.val : ℤ) - j.val = 0 then
    f (vecCoord i) * m (vecCoord j) else 0) - CellIntegral.poly c t| = _
  have same (i j : Fin 3) : (i.val : ℤ) - j.val = 0 ↔ i = j := by
    simp [sub_eq_zero, Fin.ext_iff]
  simp only [same]
  simp [sub_eq_add_neg]

theorem pairingCost_eval (c : Tensor (CellIntegral.Coeff n)) (r target e b ε : ℝ) :
    pairingCost c r target e b ε =
      b - |r^3 * (Real.pi * 4 / 3) * CellIntegral.mass c - target| -
        r^3 * (Real.pi * 4 / 3) * e + ε := by
  have moment : ((CellIntegral.moment n).eval (.cons c .nil)).get .here =
      scalar (CellIntegral.mass c) := funext (CellIntegral.moment_eval c)
  simp only [pairingCost, moment, pairBudget, ballVolume]
  expand_offset_map
  simp [Coord]
  change b - Real.sqrt ((r^3 * (Real.pi * ((4 : ℤ) : ℝ) / ((3 : ℤ) : ℝ)) *
    CellIntegral.mass c - target)^2) - r^3 * (Real.pi * ((4 : ℤ) : ℝ) / ((3 : ℤ) : ℝ)) * e = _
  simp only [Real.sqrt_sq_eq_abs, Int.cast_ofNat]

theorem tailAt_eval (f : Tensor (Vec 3)) (s r h ε : ℝ) :
    tailAt f s r h ε =
      h * (r / s)^2 - Real.sqrt (∑ i : Fin 3, (f (vecCoord i))^2) + ε := by
  unfold tailAt tailResidual
  expand_offset_map
  simp [Coord]
  change h * (r / s)^2 - Real.sqrt (∑ u : Coord [3], f u ^ 2) = _
  rw [sumVector]

theorem tailCost_eval (r h b ε : ℝ) :
    tailCost r h b ε =
      .cons (scalar (h + ε)) (.cons (scalar (b + ε)) (.cons
        (scalar (b^2 - 4 * Real.pi * (h^2 * r^3) + ε)) .nil)) := by
  unfold tailCost tailBudget
  expand_offset_map
  simp [Coord]
  refine ⟨rfl, rfl, ?_⟩
  funext o
  change b^2 - ((4 : ℤ) : ℝ) * Real.pi * (h^2 * r^3) + ε = _
  simp only [Int.cast_ofNat, scalar]

end
end AlpogeBuckmaster.Translation.OffsetEnclosure
