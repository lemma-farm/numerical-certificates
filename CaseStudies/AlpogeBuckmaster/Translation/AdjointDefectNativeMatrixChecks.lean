import Translation.AdjointDefectNativeFamily
import Translation.AdjointDefectNativePrefix
import Translation.AdjointDefectPinCartesian
import Translation.AdjointDefectPotential
import Certificate.AdjointDefectDensity

namespace AlpogeBuckmaster.Translation.InstanceData.Reduction.Native

open NumericalCertificates RealNode Breakdown AdjointDefectEnclosure
open ShiftEnclosure (vectorTensor normSq_eval)
open private secantBundlePremise from Translation.AdjointDefectSecantBundle
open private one from Translation.AppendBlock

noncomputable section

private def normShare (divisor : ℕ) : TensorMap [Vec 3] [R0] :=
  tensorMap [value] =>
    letTensor energy : R0 := ShiftEnclosure.normSq value;
    letTensor cap : R0 := ∑ᵀ over [energy] => energy/((Expr.integer divisor).fromInteger .real);
    yieldTensors [cap]

private def pointMarginInput (l : EnergyLayout P shells k) (view : TensorMap [P] [Q]) (divisor : ℕ) :
    TensorMap (P :: FullTests k) (MarginQuery Q) :=
  let data : TensorMap (P :: FullTests k) [P] := tensorMap [w,_ε,_q,_σ,_y,_h] => yieldTensors [w]
  let point : TensorMap (P :: FullTests k) [R0,Vec 3,R0] := tensorMap [_w,_ε,_q,σ,y,h] => yieldTensors [σ,y,h]
  let sample : TensorMap (P :: FullTests k) [P,Vec k,R0,Vec 3] :=
    tensorMap [w,_ε,q,σ,y,_h] => yieldTensors [w,q,σ,y]
  let charge := (sample.pipeMaps l.sample).pipeMaps (normShare divisor)
  let slack : TensorMap (P :: FullTests k) [R0] := tensorMap [_w,ε,_q,_σ,_y,_h] => yieldTensors [ε]
  ((data.pipeMaps view).pairMaps point).pairMaps (charge.pairMaps slack)

def adjointDefectQuery (q : Fin k → ℝ) (σ : ℝ) (y : Space) (h ε : ℝ) :
    Tuple Tensor (FullTests k) :=
  .cons (fun _ => ε) (.cons (fun u => q (u 0))
    (.cons (fun _ => σ) (.cons (vectorTensor y) (.cons (fun _ => h) .nil))))

private theorem pointMarginInput_eval (l : EnergyLayout P shells k) (view : TensorMap [P] [Q])
    (divisor : ℕ) (w : Tensor P) (q : Fin k → ℝ) (σ : ℝ) (y : Space) (h ε : ℝ) :
    (pointMarginInput l view divisor).eval (.cons w (adjointDefectQuery q σ y h ε)) =
      marginArgs (read view w) σ y h (‖sampleVector l w q σ y‖^2 / divisor) ε := by
  simp only [pointMarginInput, TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval]
  let f := l.sample.eval (sampleArgs w q σ y)
  let F := sampleVector l w q σ y
  change ((view.eval (.cons w .nil)).append (.cons (a := R0) (fun _ => σ) (.cons (vectorTensor y)
    (.cons (a := R0) (fun _ => h) .nil)))).append (((normShare divisor).eval f).append
      (.cons (a := R0) (fun _ => ε) .nil)) = _
  rw [one (view.eval (.cons w .nil))]
  have norm : (ShiftEnclosure.normSq (.here : Slot [Vec 3] _)).eval f = fun _ => ‖F‖^2 := by
    funext o
    apply normSq_eval .here f F _ o
    intro u
    have eta : vecCoord (u 0) = u := by
      funext i
      exact Fin.cases rfl (fun j => Fin.elim0 j) i
    exact congrArg (f.get .here) eta.symm
  have share : (normShare divisor).eval f = .cons (fun _ => ‖F‖^2 / divisor) .nil := by
    rw [one f] at norm ⊢
    change Tuple.cons (F := Tensor) (a := R0) (fun _ => ∑ u : Coord [],
      ((ShiftEnclosure.normSq (.here : Slot [Vec 3] _)).eval (.cons (f.get .here) .nil) u)/
        ((divisor : ℤ) : ℝ)) .nil = _
    rw [norm]
    simp [Coord]
  rw [share]
  rfl

/-- Compare actual matrix columns on the projected packed fields. The
radial sample supplies the bound, with a uniform share for the pin rows. -/
def nativePointMatrixCheck (layout : EnergyLayout P shells k) (view : TensorMap [P] [Q])
    (field : TensorMap [Q,R0,Vec 3] [Vec 3]) (prediction : TensorMap [Q,R0,Vec 3] [Mat 3 3])
    (divisor : ℕ) : Region P (FullTests k) :=
  ⟨[[]], (pointMarginInput layout view divisor).pipeMaps (pointSecantMargin field prediction)⟩

set_option maxHeartbeats 900000 in
theorem nativePointMatrixCheck_pass (layout : EnergyLayout P shells k) (view : TensorMap [P] [Q])
    (field : TensorMap [Q,R0,Vec 3] [Vec 3]) (prediction : TensorMap [Q,R0,Vec 3] [Mat 3 3])
    (divisor : ℕ) (w : Tensor P) (q : Fin k → ℝ) (σ : ℝ) (y : Space) (h ε : ℝ)
    (pass : (nativePointMatrixCheck layout view field prediction divisor).Mem w
      (adjointDefectQuery q σ y h ε)) :
    0 < ((pointSecantMargin field prediction).eval
      (marginArgs (read view w) σ y h (‖sampleVector layout w q σ y‖^2 / divisor) ε)).get
        .here (fun i => Fin.elim0 i) := by
  unfold nativePointMatrixCheck Region.Mem at pass
  rw [TensorMap.pipeMaps_eval] at pass
  change allPositive [[]] ((pointSecantMargin field prediction).eval
    ((pointMarginInput layout view divisor).eval (.cons w (adjointDefectQuery q σ y h ε)))) at pass
  rw [pointMarginInput_eval] at pass
  rw [one ((pointSecantMargin field prediction).eval _)] at pass
  exact pass.1 _

end
end AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
