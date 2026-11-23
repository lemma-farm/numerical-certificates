import Certificate.PotentialFlux
import Translation.FiniteMatrixMaps
import Translation.PotentialScalarEval
import Translation.AdjointDefectDensity

namespace AlpogeBuckmaster.Translation.PotentialEvaluation
open NumericalCertificates RealNode Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape
open Breakdown.CellCert.GivenFields (heightRatio qOf radialVec polarVecQ)
open Breakdown.PotentialShape
open ShiftEnclosure (normSq_eval vectorTensor)
open private scalar_one tuple_one from Translation.PotentialCylEval
open private scalar_sum from Translation.PotentialCoordinates
open private paperKey packedKey component from Translation.PotentialSeries
open private realComponents_eval from Translation.PotentialScalarEval
open private sumPositions lookup from NumericalCertificates.Real
open private withInputs inputRefs liftRefs withBound withVars scalarSlot from NumericalCertificates.DSL
noncomputable section

set_option maxHeartbeats 600000

private def fluxArgs (w : Tensor P) (A : ShapeParams) (σ : ℝ) (y : Space) :
    Tuple Tensor (FluxPrepared P) :=
  (radialArgs w A σ y).append (.cons (vectorTensor y) (.cons (fun _ => ‖y‖) .nil))

private theorem prepareFlux_eval (c : PotentialEntry.ChartLayout P) (w : Tensor P) (σ : ℝ) (y : Space) :
    (prepareFlux c).eval (sample w σ y) = fluxArgs w (scalarParams c w) σ y := by
  let env := sample w σ y
  let sq := (ShiftEnclosure.normSq (.next (.next .here) : Slot (Query P) _)).eval env
  have hs : sq = fun _ => ‖y‖^2 :=
    funext (normSq_eval _ env y (fun _ => rfl))
  simp only [prepareFlux, TensorMap.pairMaps_eval, radialPrepared_eval]
  change (radialArgs w (scalarParams c w) σ y).append
    (.cons (vectorTensor y) (.cons (a := R0) (fun _ => ∑ u : Coord [], Real.sqrt (sq u)) .nil)) = _
  simp [hs, Real.sqrt_sq (norm_nonneg _), fluxArgs]

private theorem fluxDirections_eval (w : Tensor P) (A : ShapeParams) (σ : ℝ) (y : Space) (i : Fin 3) :
    (fluxDirections P i).eval (fluxArgs w A σ y) = .cons (fun _ => radialVec y i)
      (.cons (fun _ => polarVecQ y i) .nil) := by
  simp only [fluxDirections, fluxArgs, radialArgs, Tuple.append, withInputs, inputRefs, liftRefs,
    withBound, withVars, scalarSlot, TensorMap.eval, Step.eval, sumPositions, selectTensors,
    indexEq, Expr.fromInteger, Tuple.get]
  dsimp only [HAdd.hAdd, Add.add, HSub.hSub, Sub.sub, HMul.hMul, Mul.mul, HDiv.hDiv, Div.div,
    OfNat.ofNat, Expr.eval, lookup]
  norm_num [HPow.hPow, Expr.eval, lookup, Tuple.get]
  let axial : ℝ := if (i.val : ℤ)-2=0 then 1 else 0
  let entry : ℝ := ∑ u : Coord [3],
    (if ((u 0).val : ℤ)-i.val=0 then 1 else 0) * y (u 0)/‖y‖
  have h : entry = radialVec y i := by
    simp only [entry, sumVector]
    change (∑ j : Fin 3, (if (j.val : ℤ)-i.val=0 then 1 else 0)*y j/‖y‖) = _
    have gate (j : Fin 3) : ((j.val : ℤ)-i.val=0) ↔ j=i := by
      simp [sub_eq_zero, Fin.ext_iff]
    simp [gate, ite_mul, ite_div, radialVec]
  refine ⟨funext fun _ => h, funext fun _ => ?_⟩
  change axial * (-(1-(heightRatio y)^2)) + (1-axial)*heightRatio y*entry = _
  rw [h]
  fin_cases i <;> norm_num [axial, polarVecQ, radialVec, qOf, mul_div_assoc]
  all_goals exact Or.inl rfl

private theorem mixFlux_eval (a b : ℂ) (r p : ℝ) (o : Coord []) :
    (mixFlux.eval (.cons (fun _ => a) (.cons (fun _ => b) (.cons (fun _ => r)
      (.cons (fun _ => p) .nil))))).get .here o = a*(r : ℂ) + b*(p : ℂ) := by
  simp [mixFlux, withInputs, inputRefs, liftRefs, withBound, withVars, scalarSlot, TensorMap.eval,
    Step.eval, sumPositions, selectTensors, Expr.eval, lookup, Tuple.get]

private theorem componentTuple (s : PotentialSeries.ScalarLayout P) (w : Tensor P)
    (A : ShapeParams) (κ : FieldKey) (b : PotComponent) (σ : ℝ) (y : Space)
    (valid : IsJetAxis (s.decode w).amp.tAxis 0 1 ∧ IsJetAxis (s.decode w).amp.xAxis (-1) 1) :
    ((scalarPotential s (labelTime κ.label) (labelAzimuth A.azimuthOrder κ.label+b.shift)
      κ.phaseIndex b.carriesSine).eval (radialArgs w A σ y)) =
      .cons (fun _ => PotentialShape.scalarValue A κ (labelAzimuth A.azimuthOrder κ.label+b.shift)
        b.carriesSine (s.decode w) σ y) .nil := by
  let data := PotentialEntry.read s.jet w
  obtain ⟨p,_,_,_⟩ := JetSpline.selected_cell s.t data 0 0 1 0 valid.1 zero_lt_one ⟨le_rfl,zero_le_one⟩
  obtain ⟨q,_,_,_⟩ := JetSpline.selected_cell s.x data (s.t.cells+1) (-1) 1 0 valid.2
    (by norm_num) (by constructor <;> norm_num)
  apply scalar_one
  intro o
  exact scalarPotential_eval s A κ _ _ w σ y o (Nat.zero_lt_of_lt p.isLt)
    (Nat.zero_lt_of_lt q.isLt) valid.1.sorted valid.2.sorted

attribute [local irreducible] fluxDirections mixFlux

private theorem fluxComponent_eval (ch : PotentialEntry.ChartLayout P)
    (s : PotentialSeries.Layout P) (w : (PotentialSeries.certificate s).witness)
    (κ : PotentialSeries.Key) (hk : κ ∈ s.keys) (i : Fin 3) (b : PotComponent) (σ : ℝ) (y : Space) :
    (fluxComponent (s.data κ) κ i (component b)).eval (fluxArgs w.val (scalarParams ch w.val) σ y) =
      .cons (fun _ => fluxVector (scalarParams ch w.val) (paperKey κ)
        ((PotentialSeries.decode s w.val).data (paperKey κ)) b σ y i) .nil := by
  let v := w.val
  let A := scalarParams ch v
  let D := (PotentialSeries.decode s v).data (paperKey κ)
  let R := radialArgs v A σ y
  let V := fluxArgs v A σ y
  let mode (t : PotentialSeries.ScalarLayout P) :=
    scalarPotential t (labelTime (paperKey κ).label) (labelAzimuth A.azimuthOrder (paperKey κ).label+b.shift)
      (paperKey κ).phaseIndex b.carriesSine
  let sp := (s.data κ).radialFlux (component b)
  let sq := (s.data κ).polarFlux (component b)
  have a := PotentialSeries.axes_of_pass (PotentialSeries.scalar_pass s w κ hk .radialFlux (component b))
  have d := PotentialSeries.axes_of_pass (PotentialSeries.scalar_pass s w κ hk .polarFlux (component b))
  have ea : (mode sp).eval R = .cons (fun _ => componentValue A (paperKey κ) D.radialFlux b σ y) .nil :=
    componentTuple sp v A (paperKey κ) b σ y a
  have ed : (mode sq).eval R = .cons (fun _ => componentValue A (paperKey κ) D.polarFlux b σ y) .nil :=
    componentTuple sq v A (paperKey κ) b σ y d
  apply scalar_one
  intro o
  have unfoldMode : ((fluxComponent (s.data κ) κ i (component b)).eval V).get .here o =
      (mixFlux.eval ((((mode sp).eval R).append ((mode sq).eval R)).append
        ((fluxDirections P i).eval V))).get .here o := by
    cases b <;> simp only [fluxComponent, TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval] <;> rfl
  rw [unfoldMode, ea, ed, fluxDirections_eval]
  exact mixFlux_eval _ _ _ _ o

attribute [local irreducible] fluxComponent

private theorem fluxColumnTerm_eval (ch : PotentialEntry.ChartLayout P) (s : PotentialSeries.Layout P)
    (w : (PotentialSeries.certificate s).witness) (κ : PotentialSeries.Key) (hk : κ ∈ s.keys)
    (i a : Fin 3) (σ : ℝ) (y : Space) :
    ((fluxColumnTerm (s.data κ) κ i).eval (fluxArgs w.val (scalarParams ch w.val) σ y)).get
      .here (vecCoord a) =
      (coordsOfComponents
        (fluxVector (scalarParams ch w.val) (paperKey κ) ((PotentialSeries.decode s w.val).data (paperKey κ)) .plus σ y i)
        (fluxVector (scalarParams ch w.val) (paperKey κ) ((PotentialSeries.decode s w.val).data (paperKey κ)) .minus σ y i)
        (fluxVector (scalarParams ch w.val) (paperKey κ) ((PotentialSeries.decode s w.val).data (paperKey κ)) .axial σ y i)
        a).re := by
  let A := scalarParams ch w.val
  let V := fluxArgs w.val A σ y
  let F := (PotentialSeries.decode s w.val).data (paperKey κ)
  let C (b : PotentialSeries.Component) := (fluxComponent (s.data κ) κ i b).eval V
  let v (b : PotComponent) := fluxVector A (paperKey κ) F b σ y i
  simp only [fluxColumnTerm, TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval]
  change (realComponents.eval (((C .plus).append (C .minus)).append (C .axial))).get .here (vecCoord a) =
    (coordsOfComponents (v .plus) (v .minus) (v .axial) a).re
  have hp : C .plus = .cons (fun _ => v .plus) .nil := fluxComponent_eval ch s w κ hk i .plus σ y
  have hm : C .minus = .cons (fun _ => v .minus) .nil := fluxComponent_eval ch s w κ hk i .minus σ y
  have hz : C .axial = .cons (fun _ => v .axial) .nil := fluxComponent_eval ch s w κ hk i .axial σ y
  rw [hp, hm, hz]
  exact realComponents_eval _ _ _ a

private theorem placeColumn_eval (i : Fin 3) (v : Tensor (Vec 3)) (a b : Fin 3) :
    ((placeColumn i).eval (.cons v .nil)).get .here (pairCoord a b) =
      if b=i then v (vecCoord a) else 0 := by
  let δ (x y : Fin 3) := ((if ((x.val : ℤ)-y.val)=0 then 1 else 0 : ℤ) : ℝ)
  have hδ (x y : Fin 3) : δ x y = if x=y then 1 else 0 := by
    simp [δ, sub_eq_zero, Fin.ext_iff, apply_ite]
  change (∑ u : Coord [3], δ b i * v u * δ a (u 0)) = _
  rw [sumVector]
  change (∑ j : Fin 3, δ b i * v (vecCoord j) * δ a j) = _
  simp [hδ, mul_ite, ite_mul]

attribute [local irreducible] placeColumn fluxColumnTerm

open PinCartesian (sumMatrices_eval matCoordEta)

attribute [local irreducible] fluxField

/-- The flux matrix uses the paper's physical radial and polar vectors,
with the amplitude coefficients and chart read from the same witness. -/
theorem fluxField_eval (c : PotentialEntry.ChartLayout P) (s : PotentialSeries.Layout P)
    (w : (PotentialSeries.certificate s).witness) (σ : ℝ) (y : Space) :
    (fluxField c s).eval (sample w.val σ y) = .cons
      (AdjointDefectEnclosure.matrixTensor (fluxMap (scalarParams c w.val) (PotentialSeries.decode s w.val) σ y)) .nil := by
  let A := scalarParams c w.val
  let S := PotentialSeries.decode s w.val
  rw [AdjointDefectEnclosure.matrixTensor_fluxMap, tuple_one ((fluxField c s).eval _)]
  apply congrArg (fun v : Tensor (Mat 3 3) => Tuple.cons v .nil)
  funext u
  let a := u 0
  let b := u 1
  rw [← matCoordEta u]
  change ((fluxField c s).eval (sample w.val σ y)).get .here (pairCoord a b) = fluxEntry A S σ y a b
  rw [fluxField, TensorMap.pipeMaps_eval, prepareFlux_eval, sumMatrices_eval, ← Fin.sum_univ_def]
  let V := fluxArgs w.val A σ y
  let F (i : Fin 3) := (sumVectors (fun q => fluxColumnTerm (s.data q) q i) s.keys.toFinset.toList).eval V
  have col (i : Fin 3) : ((placeColumn i).eval (F i)).get .here (pairCoord a b) =
      if b=i then (F i).get .here (vecCoord a) else 0 := by
    rw [tuple_one (F i)]
    exact placeColumn_eval _ _ _ _
  simp only [TensorMap.pipeMaps_eval]
  change (∑ i : Fin 3, ((placeColumn i).eval (F i)).get .here (pairCoord a b)) = _
  simp only [col, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [show (F b).get .here (vecCoord a) = _ from sumVectors_eval _ _ _ a, Finset.sum_map_toList]
  have hkeys : S.keys = s.keys.toFinset.image paperKey := by
    ext κ
    change κ ∈ (s.keys.map paperKey).toFinset ↔ _
    simp [Finset.mem_image, List.mem_map]
  have injective : Function.Injective paperKey := fun a b e => show a = b from congrArg packedKey e
  rw [fluxEntry, hkeys, Finset.sum_image injective.injOn]
  simp only [Complex.re_sum]
  exact Finset.sum_congr rfl fun κ hκ =>
    fluxColumnTerm_eval c s w κ (List.mem_toFinset.mp hκ) b a σ y

end
end AlpogeBuckmaster.Translation.PotentialEvaluation
