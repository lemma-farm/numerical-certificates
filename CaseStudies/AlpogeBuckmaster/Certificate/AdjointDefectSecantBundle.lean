import Certificate.AdjointDefectEnergyBundle
import Certificate.AdjointDefectDualLimit

namespace AlpogeBuckmaster.Translation.AdjointDefectEnclosure

open NumericalCertificates RealNode

abbrev FullTests (k : ℕ) := Tests k ++ [R0]

def radialProjection (P : TensorTy) (k : ℕ) :
    TensorMap (P :: FullTests k) (P :: Tests k) :=
  tensorMap [w,ε,q,σ,y,_h] => yieldTensors [w,ε,q,σ,y]

def secantProjection (P : TensorTy) (k : ℕ) :
    TensorMap (P :: FullTests k) (ParameterSecantTest P k) :=
  tensorMap [w,ε,q,σ,y,h] => yieldTensors [w,q,σ,y,h,ε]

def secantCheck (layout : EnergyLayout P m k) (program : TensorMap (ParameterSecantQuery P k) [Vec 3]) :
    Region P (FullTests k) :=
  ⟨[[]], (secantProjection P k).pipeMaps (radialSecantMargin layout program)⟩

def secantBundleChecks (radial : Region P (Tests k))
    (secants : List (EnergyLayout P m k × TensorMap (ParameterSecantQuery P k) [Vec 3])) :
    List (Region P (FullTests k)) :=
  ⟨radial.shapes, (radialProjection P k).pipeMaps radial.residuals⟩ ::
    secants.map fun (layout, program) => secantCheck layout program

/-- The radial envelopes, scalar budgets and the secant comparisons share
one candidate and one positive residual slack. -/
def secantBundle (layouts : List (EnergyLayout P m k)) (b : BudgetLayout P k) (j : Fin k)
    (secants : List (EnergyLayout P m k × TensorMap (ParameterSecantQuery P k) [Vec 3])) :
    Certificate P (FullTests k) where
  premise := ⟨[[],[],[]], tensorMap [_w,ε,_q,_σ,_y,h] =>
    letTensor gap : R0 := ∑ᵀ over [h] => 1-h;
    yieldTensors [ε,h,gap]⟩
  conclusion := (secantBundleChecks (energyBundle layouts b j).conclusion secants).foldr
    Region.inter ⟨[], tensorMap [_w,_ε,_q,_σ,_y,_h] => yieldTensors []⟩

end AlpogeBuckmaster.Translation.AdjointDefectEnclosure
