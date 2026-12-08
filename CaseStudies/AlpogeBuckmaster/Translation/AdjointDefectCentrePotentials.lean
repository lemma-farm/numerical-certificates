import Certificate.AdjointDefectCentrePotentials
import Translation.PotentialScalarEval
import Translation.PotentialEntries
import Translation.AdjointDefectLipschitz
import Translation.AdjointDefectDensity

namespace AlpogeBuckmaster.Translation.AdjointDefectEnclosure

open NumericalCertificates RealNode Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape
open AdjointDefect PotentialEvaluation PotentialShape
open private pressureTerm addPressure pressureSum from Certificate.AdjointDefectCentrePotentials
open private paper_key_mem from Translation.PotentialScalarEval
open private scalar_one from Translation.PotentialCylEval
open private paperKey packedKey from Translation.PotentialSeries
open private scalar_tuple from Translation.AdjointDefectDensity
open private scalar_sum from Translation.PotentialCoordinates
open private withInputs inputRefs liftRefs withBound withVars scalarSlot from NumericalCertificates.DSL
open private sumPositions lookup from NumericalCertificates.Real

noncomputable section
set_option maxHeartbeats 950000

private theorem addPressure_eval (a b : ℝ) :
    addPressure.eval (.cons (fun _ => a) (.cons (fun _ => b) .nil)) =
    .cons (fun _ => a+b) .nil := by
  apply scalar_tuple
  intro o
  simp only [addPressure, withInputs, inputRefs, liftRefs, withBound, withVars, scalarSlot, TensorMap.eval,
    Step.eval, sumPositions, selectTensors, Tuple.get]
  dsimp only [HAdd.hAdd, Add.add, Expr.eval, lookup, Tuple.get]
  simp [Coord]
  rfl

private theorem pressureTerm_eval (c : PotentialEntry.ChartLayout P) (s : PotentialSeries.Layout P)
    (w : (PotentialSeries.certificate s).witness) (key : PotentialSeries.Key)
    (hk : key ∈ s.keys.toFinset) (σ : ℝ) (y : Space) :
    (pressureTerm (s.data key).pressure key).eval (radialArgs w.val (scalarParams c w.val) σ y) =
      .cons (fun _ => (scalarValue (scalarParams c w.val) (paperKey key)
        (labelAzimuth ProfileKey.azimuthOrder (paperKey key).label) false
        ((PotentialSeries.decode s w.val).data (paperKey key)).pressure σ y).re) .nil := by
  let p := (s.data key).pressure
  let v := PotentialEntry.read p.jet w.val
  let A := scalarParams c w.val
  let κ := paperKey key
  have valid := (PotentialSeries.valid s w).pressure_class κ (paper_key_mem s w.val key hk)
  change IsJetClass 0 0 (p.decode w.val).amp at valid
  obtain ⟨a,_,_,_⟩ := JetSpline.selected_cell p.t v 0 0 1 0 valid.t_axis zero_lt_one ⟨le_rfl,zero_le_one⟩
  obtain ⟨b,_,_,_⟩ := JetSpline.selected_cell p.x v (p.t.cells+1) (-1) 1 0 valid.x_axis
    (by norm_num) (by constructor <;> norm_num)
  have re (o : Coord []) := scalarPotential_eval p A κ (labelAzimuth ProfileKey.azimuthOrder κ.label)
    false w.val σ y o (Nat.zero_lt_of_lt a.isLt) (Nat.zero_lt_of_lt b.isLt)
      valid.t_axis.sorted valid.x_axis.sorted
  rw [pressureTerm, TensorMap.pipeMaps_eval]
  have hp : (scalarPotential p (2*key.1.2-key.1.1) (key.1.1*ProfileKey.azimuthOrder) key.2 false).eval
    (radialArgs w.val A σ y) = .cons (fun _ => scalarValue A κ
      (labelAzimuth ProfileKey.azimuthOrder κ.label) false (p.decode w.val) σ y) .nil := by
    apply scalar_one
    exact re
  rw [hp]
  apply scalar_tuple
  intro o
  change (∑ _ : Coord [], (scalarValue A κ (labelAzimuth ProfileKey.azimuthOrder κ.label)
    false (p.decode w.val) σ y).re) = _
  simp only [scalar_sum]
  rfl

/-- This pressure projection reads the same spline and chart as
`PotentialEntry.withPotentials`, including its totalized values on cuts. -/
theorem pressureField_eval (s : PotentialEntry.Layout P n k) (w : (PotentialEntry.certificate s).witness)
    (m : ℕ) (j : Fin k) (hj : j ∈ s.active) (σ : ℝ) (y : Space) :
    (pressureField s j).eval (fieldPoint w.val σ y) =
      .cons (fun _ => (((PotentialEntry.decode s w.val m).series j).toPotentialData
        ((PotentialEntry.decode s w.val m).params j)).pressure σ y) .nil := by
  let L := s.series j
  let A := scalarParams (s.seriesChart j) w.val
  let S := PotentialSeries.decode L w.val
  let f (κ : FieldKey) := scalarValue A κ (labelAzimuth ProfileKey.azimuthOrder κ.label)
    false (S.data κ).pressure σ y
  let R := radialArgs w.val A σ y
  have go (js : List PotentialSeries.Key) (sub : ∀ key ∈ js, key ∈ L.keys.toFinset) :
      (pressureSum L js).eval R = .cons (fun _ => (js.map fun κ => (f (paperKey κ)).re).sum) .nil := by
    induction js with
    | nil =>
      apply scalar_tuple
      intro o
      rfl
    | cons key rest ih =>
      simp only [pressureSum, TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval, List.map_cons, List.sum_cons]
      rw [show (pressureTerm (L.data key).pressure key).eval R =
        .cons (fun _ => (f (paperKey key)).re) .nil from
        pressureTerm_eval (s.seriesChart j) L (PotentialEntry.seriesWitness s w j hj) key (sub key (by simp)) σ y,
        ih (fun b hb => sub b (by simp [hb]))]
      exact addPressure_eval _ _
  rw [pressureField, TensorMap.pipeMaps_eval, show fieldPoint w.val σ y = sample w.val σ y from rfl,
    radialPrepared_eval]
  change (pressureSum L L.keys.toFinset.toList).eval R = .cons (fun _ => (∑ κ ∈ S.keys, f κ).re) .nil
  rw [go _ (by simp), Finset.sum_map_toList]
  have hkeys : S.keys = L.keys.toFinset.image paperKey := by
    ext κ
    change κ ∈ (L.keys.map paperKey).toFinset ↔ _
    simp [Finset.mem_image, List.mem_map]
  have injective : Function.Injective paperKey := fun a b e => show a = b from congrArg packedKey e
  rw [hkeys, Finset.sum_image injective.injOn, Complex.re_sum]

end
end AlpogeBuckmaster.Translation.AdjointDefectEnclosure
