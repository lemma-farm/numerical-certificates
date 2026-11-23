import Certificate.PressureTensor
import Translation.CartesianChartJet
import Translation.MovedKeyPhase
import Translation.PressureKey
import Translation.AppendBlock

namespace AlpogeBuckmaster.Translation.PressureShape
open NumericalCertificates RealNode ProfileKey
open Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape
open Breakdown.CellCert.GivenFields (heightRatio)
open ShiftEnclosure (packedEntry vectorTensor)
open private header_entry header_length from Translation.PressureKey
open private movedPhase_prepared from Translation.MovedKeyPhase
open private inputRefs from NumericalCertificates.DSL
open private select_all from Translation.AppendBlock
open private entry from Certificate.ProfileKey
noncomputable section

def tensorRadialLog (y : Space) : Tensor (Vec 3) :=
  fun j => inner ℝ y (unitVector (j 0))/‖y‖^2

def tensorRadialChart (P : ShapeParams) (y : Space) : Tensor (Vec 3) :=
  fun j => radialChartDirectional P y (unitVector (j 0))

def tensorHeightChart (y : Space) : Tensor (Vec 3) :=
  fun j => heightChartDirectional y (unitVector (j 0))

def tensorAngleChart (y : Space) : Tensor (Vec 3) :=
  fun j => angularDirectional y (unitVector (j 0))

def projectedHeader (c : ProfileField.Chart) (w : Tensor (Vec n)) :
    Tensor (ProfileKey.Data (evaluationLayout c)) :=
  block w 0 (ProfileKey.Data (evaluationLayout c)).shape.head!

def preparedChart (c : ProfileField.Chart) (w : Tensor (Vec n)) (p : Tensor (Vec m))
    (P : ShapeParams) (q : Tensor (Vec c.parameters)) (σ : ℝ) (y : Space) :
    Tuple Tensor (PreparedArgs (evaluationLayout c) m) :=
  .cons p (.cons (projectedHeader c w) (.cons (fun _ => chartCoord P y)
    (.cons (fun _ => heightRatio y) (.cons (vectorTensor y) (.cons (fun _ => ‖y‖)
      (.cons (fun _ => ‖y‖^2) (.cons q (.cons (fun _ => σ) .nil))))))))

def chartJetArgs (P : ShapeParams) (y : Space) : Tuple Tensor Directions :=
  .cons (tensorRadialLog y) (.cons (tensorRadialChart P y)
    (.cons (tensorHeightChart y) (.cons (tensorAngleChart y) .nil)))

def pointChart (c : ProfileField.Chart) (w : Tensor (Vec n)) (p : Tensor (Vec m))
    (P : ShapeParams) (q : Tensor (Vec c.parameters)) (σ : ℝ) (y : Space) :
    Tuple Tensor (AtPoint (evaluationLayout c) m) :=
  (preparedChart c w p P q σ y).append (chartJetArgs P y)

def pressureInputs (c : ProfileField.Chart) (w : Tensor (Vec n)) (p : Tensor (Vec m))
    (q : Tensor (Vec c.parameters)) (σ : ℝ) (y : Space) : Tuple Tensor (Input c n m) :=
  .cons w (.cons p (.cons q (.cons (fun _ => σ) (.cons (vectorTensor y) .nil))))

private theorem header_matches (c : ProfileField.Chart) (rs : List ProfileField.Member)
    (w : Tensor (ProfileField.Data c rs)) (i : ℕ) (hi : i < ProfileField.header c) :
    packedEntry (projectedHeader c w) 0 i = packedEntry w 0 i :=
  header_entry c axisStub axisStub le_rfl le_rfl rs w i hi

private theorem projectedHeader_length (c : ProfileField.Chart) (rs : List ProfileField.Member)
    (w : Tensor (ProfileField.Data c rs)) :
    vectorEntry (projectedHeader c w) 0 = (ProfileField.shapeParams c rs w).chartLength :=
  (header_matches c rs w 0 (by change 0 < (1+_+_)+2+_; omega)).trans (header_length c rs w)

private theorem pressureChart_eval (c : ProfileField.Chart) (rs : List ProfileField.Member)
    (w : Tensor (ProfileField.Data c rs)) (p : Tensor (Vec m))
    (q : Tensor (Vec c.parameters)) (σ : ℝ) (y : Space) :
    (pressureChart c).eval (pressureInputs c w p q σ y) =
      preparedChart c w p (ProfileField.shapeParams c rs w) q σ y := by
  unfold pressureChart
  rw [TensorMap.pairMaps_eval,TensorMap.pipeMaps_eval]
  have h := prepare_space (evaluationLayout c) (projectedHeader c w) q (fun _ => σ) y _
    (projectedHeader_length c rs w)
  change (Tuple.cons (F:=Tensor) (a:=Vec m) p .nil).append
    ((prepare (evaluationLayout c)).eval
      (.cons (projectedHeader c w) (.cons q (.cons (fun _ => σ) (.cons (vectorTensor y) .nil))))) = _
  exact congrArg ((Tuple.cons (F:=Tensor) (a:=Vec m) p .nil).append) h

set_option maxHeartbeats 600000 in
private theorem chartDirections_eval (c : ProfileField.Chart) (rs : List ProfileField.Member)
    (w : Tensor (ProfileField.Data c rs)) (p : Tensor (Vec m))
    (q : Tensor (Vec c.parameters)) (σ : ℝ) (y : Space) :
    let P := ProfileField.shapeParams c rs w
    (pressureDirections (evaluationLayout c)).eval (preparedChart c w p P q σ y) = chartJetArgs P y := by
  intro P
  simp only [pressureDirections,TensorMap.pipeMaps_eval]
  let v := projectedHeader c w
  let read := (entry (.here : Slot [ProfileKey.Data (evaluationLayout c),Vec 3,R0] _) 0).eval
    (.cons v (.cons (vectorTensor y) (.cons (fun _ => ‖y‖) .nil)))
  change cartesianChartJet.eval (.cons (vectorTensor y) (.cons (fun _ => ‖y‖) (.cons read .nil))) = _
  have length : read = fun _ => P.chartLength := by
    funext o
    exact (sum_delta_vector v 0).trans (projectedHeader_length c rs w)
  exact (congrArg (fun L : Tensor R0 => cartesianChartJet.eval
    (.cons (vectorTensor y) (.cons (fun _ => ‖y‖) (.cons L .nil)))) length).trans
    (cartesianChartJet_eval P y)

private theorem identity_eval (env : Tuple Tensor Γ) :
    (.ret (inputRefs Γ) : TensorMap Γ Γ).eval env = env :=
  select_all env

theorem pressurePoint_eval (c : ProfileField.Chart) (rs : List ProfileField.Member)
    (w : Tensor (ProfileField.Data c rs)) (p : Tensor (Vec m))
    (q : Tensor (Vec c.parameters)) (σ : ℝ) (y : Space) :
    (pressurePoint c).eval (pressureInputs c w p q σ y) =
      pointChart c w p (ProfileField.movedShapeParams c rs w q) q σ y := by
  unfold pressurePoint
  rw [TensorMap.pipeMaps_eval,pressureChart_eval c rs w p q σ y,TensorMap.pairMaps_eval,identity_eval,
    chartDirections_eval c rs w p q σ y]
  rfl

theorem phaseAt_eval (c : ProfileField.Chart) (rs : List ProfileField.Member)
    (w : (ProfileField.certificate c rs).witness)
    (p : Tensor (Vec m)) (q : Tensor (Vec c.parameters)) (σ : ℝ) (y : Space)
    (k : PressureKey.Key) (offAxis : y 0 ≠ 0 ∨ y 1 ≠ 0) :
    let s := evaluationLayout c
    let P := ProfileField.movedShapeParams c rs w.val q
    let env := pointChart c w.val p P q σ y
    ((pressurePhaseMap s k).eval ((pressurePhaseArgs s).eval env)) =
      .cons (fun _ => keyPhase P k.paperKey σ y) (.cons (fun _ => (k.phaseIndex : ℝ)*
        phaseSlope P (chartCoord P y)) .nil) := by
  intro s P env
  let v := projectedHeader c w.val
  have a := movedPhase_prepared c rs s.toMeshLayout (evaluationKey k) w v
    (fun i hi => header_matches c rs w.val i hi) q σ y
  change (pressurePhaseMap s k).eval (.cons v (.cons (fun _ => chartCoord P y)
    (.cons (fun _ => heightRatio y) (.cons (vectorTensor y) (.cons (fun _ => ‖y‖)
      (.cons (fun _ => ‖y‖^2) (.cons q (.cons (fun _ => σ) .nil)))))))) = _
  have no : ¬((y 0 = 0 ∧ y 1 = 0) ∧ (evaluationKey k).azimuth ≠ 0) := by
    intro both
    exact offAxis.elim (fun nz => nz both.1.1) (fun nz => nz both.1.2)
  simpa only [ite_eq_right no] using! a

end
end AlpogeBuckmaster.Translation.PressureShape
