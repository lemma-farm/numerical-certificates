import Translation.AdjointDefectDualLimit
import Translation.AppendBlock

namespace AlpogeBuckmaster.Translation.AdjointDefectEnclosure

open NumericalCertificates RealNode Breakdown
open private one from Translation.AppendBlock
noncomputable section

/-- Read a secant program's field data through a parent candidate projection,
keeping the affine coordinate, time, physical point and step intact. -/
def secantOnView (p : TensorMap [P] [A])
    (f : TensorMap (ParameterSecantQuery A k) [Vec 3]) :
    TensorMap (ParameterSecantQuery P k) [Vec 3] :=
  let data : TensorMap (ParameterSecantQuery P k) [P] := tensorMap [w,_q,_σ,_y,_h] => yieldTensors [w]
  let query : TensorMap (ParameterSecantQuery P k) [Vec k,R0,Vec 3,R0] :=
    tensorMap [_w,q,σ,y,h] => yieldTensors [q,σ,y,h]
  ((data.pipeMaps p).pairMaps query).pipeMaps f

theorem secantOnView_eval (p : TensorMap [P] [A])
    (f : TensorMap (ParameterSecantQuery A k) [Vec 3]) (w : Tensor P)
    (q : Fin k → ℝ) (σ : ℝ) (y : Space) (h : ℝ) :
    (secantOnView p f).eval (radialSecantArgs w q σ y h) =
      f.eval (radialSecantArgs (PotentialEntry.read p w) q σ y h) := by
  simp only [secantOnView, TensorMap.pairMaps_eval, TensorMap.pipeMaps_eval]
  change f.eval ((p.eval (.cons w .nil)).append _) = _
  rw [one (p.eval _)]
  rfl

theorem radialSecantSample_onView (p : TensorMap [P] [A])
    (f : TensorMap (ParameterSecantQuery A k) [Vec 3]) (w : Tensor P)
    (q : Fin k → ℝ) (σ : ℝ) (y : Space) (h : ℝ) :
    radialSecantSample (secantOnView p f) w q σ y h =
      radialSecantSample f (PotentialEntry.read p w) q σ y h := by
  simp only [radialSecantSample, secantOnView_eval]

end
end AlpogeBuckmaster.Translation.AdjointDefectEnclosure
