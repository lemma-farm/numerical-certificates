import Auxiliary.OffsetEnclosureCandidate
import Auxiliary.Displacement

namespace AlpogeBuckmaster.Translation.OffsetEnclosure
open NumericalCertificates RealNode Breakdown
open InstantiationCandidate (Layout)
open ShiftEnclosure (vectorTensor)
open private dataMap from Certificate.AppendBlock
open private exteriorArgs exteriorKeep exteriorGate from Certificate.OffsetEnclosureCandidate
open private one from Translation.AppendBlock
open private withInputs inputRefs liftRefs withBound withVars scalarSlot from NumericalCertificates.DSL
open private sumPositions lookup from NumericalCertificates.Real
noncomputable section

theorem tailScalars_eval (s : Layout n) (m row : ℕ) (w : Tensor (Data s m)) (ε t : ℝ)
    (q : Fin (count s) → ℝ) (y : Space) :
    (tailScalars s m row).eval (sampled s m w ε t q y) =
      .cons (scalar (profile s (baseData s m w)).matchRadius)
        (.cons (scalar ‖y‖) (.cons (scalar (tailHeight s m w row))
          (.cons (scalar (tailBound s m w row)) (.cons (scalar ε) .nil)))) := by
  simp only [tailScalars, dataMap, TensorMap.pairMaps_eval, TensorMap.pipeMaps_eval]
  let env := sampled s m w ε t q y
  let point : Slot (Sample s m) (Vec 3) :=
    .next (.next (.next (.next (.next .here))))
  let block : Slot (Sample s m) (Block s m) := .next .here
  let square : Tensor R0 := (ShiftEnclosure.normSq point).eval env
  let norm : Tensor R0 := fun _ => ∑ i : Coord [], Real.sqrt (square i)
  have pointNorm : norm = scalar ‖y‖ := by
    funext o
    have sq (u : Coord []) : square u = ‖y‖^2 :=
      ShiftEnclosure.normSq_eval point env y (fun _ => rfl) u
    simp [norm, scalar, sq, Coord, Real.sqrt_sq (norm_nonneg _)]
  let height := (ShiftEnclosure.readAt block (tailOffset (count s) m row)).eval env
  let bound := (ShiftEnclosure.readAt block (tailOffset (count s) m row+1)).eval env
  have height_eq : height = scalar (tailHeight s m w row) := by
    funext o
    exact ShiftEnclosure.readAt_eval block _ env o
  have bound_eq : bound = scalar (tailBound s m w row) := by
    funext o
    exact ShiftEnclosure.readAt_eval block _ env o
  change (((radiusInput s).eval (.cons (baseData s m w) .nil)).append
    (.cons norm (.cons height (.cons bound (.cons (scalar ε) .nil))))) = _
  rw [radiusInput_eval, pointNorm, height_eq, bound_eq]
  rfl

private theorem exteriorGate_eval (v r s ε : ℝ) (o : Coord []) :
    (exteriorGate.eval (.cons (scalar v) (.cons (scalar r) (.cons (scalar s) (.cons (scalar ε) .nil))))).get .here o = ((s-r+|s-r|)/2) * v + ε := by
  unfold exteriorGate
  simp only [withInputs, inputRefs, liftRefs, withBound, withVars, scalarSlot,
    TensorMap.eval, Step.eval, sumPositions, selectTensors, Tuple.get, lookup, Expr.eval, scalar]
  simp [Coord]
  left
  change (s-r+Real.sqrt ((s-r)^2))/((2:ℤ):ℝ) = _
  simp only [Real.sqrt_sq_eq_abs, Int.cast_ofNat]

theorem exteriorResidual_eval (f : Tensor (Vec 3)) (r s h b ε : ℝ) (o : Coord []) :
    (exteriorResidual.eval (.cons f (.cons (scalar r) (.cons (scalar s) (.cons (scalar h)
      (.cons (scalar b) (.cons (scalar ε) .nil))))))).get .here o =
      ((s-r+|s-r|)/2) * tailAt f s r h 0 + ε := by
  let input : Tuple Tensor [Vec 3,R0,R0,R0,R0,R0] :=
    .cons f (.cons (scalar r) (.cons (scalar s) (.cons (scalar h)
      (.cons (scalar b) (.cons (scalar ε) .nil)))))
  let a : Tuple Tensor [Vec 3,R0,R0,R0,R0] :=
    .cons f (.cons (scalar s) (.cons (scalar r) (.cons (scalar h) (.cons (scalar 0) .nil))))
  have args : exteriorArgs.eval input = a := by
    change Tuple.cons (F := Tensor) (a := Vec 3) f (.cons (scalar s) (.cons (scalar r) (.cons (scalar h)
      (Tuple.cons (F := Tensor) (a := R0) (fun _ : Coord [] => ((0:ℤ):ℝ)) .nil)))) = _
    simp [a]
    rfl
  have margin : tailResidual.eval a = .cons (scalar (tailAt f s r h 0)) .nil := by
    rw [one (tailResidual.eval a)]
    congr 1
  change (exteriorResidual.eval input).get .here o = _
  simp only [exteriorResidual, TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval, args, margin]
  exact exteriorGate_eval _ _ _ _ _

end
end AlpogeBuckmaster.Translation.OffsetEnclosure
