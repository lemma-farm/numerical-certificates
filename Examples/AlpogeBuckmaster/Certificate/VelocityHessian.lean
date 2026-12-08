import Certificate.VelocityFrameHessian
import Certificate.FarFieldMeanFromHessian

namespace AlpogeBuckmaster.Translation.VelocityHessian

open NumericalCertificates RealNode ComplexNode ProfileField
open VelocityProduct (PhaseJet VectorJet FrameJet)
open private sumMaps from Auxiliary.FourierReferenceTensor

abbrev Query (c : Chart) (r : Member) := [r.localData c,Vec c.parameters,R0,Vec 3]
abbrev DirectionQuery (c : Chart) (r : Member) := Query c r ++ [Vec 3,Vec 3]

def directionJet (c : Chart) (r : Member) (phase : TensorMap (DirectionQuery c r) PhaseJet)
    (reduced : TensorMap (DirectionQuery c r) VectorJet) : TensorMap (DirectionQuery c r) VectorJet :=
  let vectors : TensorMap (DirectionQuery c r) [Vec 3,Vec 3,Vec 3] :=
    tensorMap [_w,_q,_σ,y,v,u] => yieldTensors [y,v,u]
  (phase.pairMaps ((vectors.pipeMaps VelocityChart.frameJetMap).pairMaps reduced)).pipeMaps
    VelocityProduct.product

/-- The first tensor index is the field coordinate. The second is the outer
Cartesian derivative and the third is the inner Cartesian derivative. -/
def index : Fin 3 × Fin 3 × Fin 3 ≃ Fin 27 :=
  (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv

private def basisQuery (c : Chart) (r : Member) (j l : Fin 3) :
    TensorMap (Query c r) (DirectionQuery c r) :=
  tensorMap [w,q,σ,y] =>
    letTensor v : Vec 3 := ∑ᵀ (k) over [] => δ[k,.integer j.val];
    letTensor u : Vec 3 := ∑ᵀ (k) over [] => δ[k,.integer l.val];
    yieldTensors [w,q,σ,y,v,u]

private def basisOutput (j l : Fin 3) : TensorMap VectorJet [CVec 27] :=
  tensorMap [_a,_av,_aw,avw] =>
    letTensor out : CVec 27 := ∑ᵀ (k) over [avw[i] as x] =>
      x * δ[k,.integer l.val+3*(.integer j.val)+9*i];
    yieldTensors [out]

/-- Collect the nine pairs of Cartesian basis directions for one key. -/
def representative (c : Chart)
    (jet : (r : Member) → TensorMap (DirectionQuery c r) VectorJet) :
    FourierReference.Representative c 27 :=
  fun r => sumMaps (List.ofFn fun p : Fin 9 =>
    let (j,l) := (finProdFinEquiv : Fin 3 × Fin 3 ≃ Fin 9).symm p
    ((basisQuery c r j l).pipeMaps (jet r)).pipeMaps (basisOutput j l))

/-- The common mirror-knot mask multiplies the completed complex sum. -/
def maskedMode : TensorMap [CVec 27,R0] [FarFieldVort.HessianMode] :=
  tensorMap [flat,gateValue] =>
    letTensor out : FarFieldVort.HessianMode := ∑ᵀ (i,j,l) over [flat[k] as x,gateValue] =>
      Expr.toComplex gateValue * x * δ[k,l+3*j+9*i];
    yieldTensors [out]

/-- Take the real Cartesian Hessian after summing the complex field. -/
def maskedPhysical : TensorMap [CVec 27,R0] [DefectFields.H3] :=
  tensorMap [flat,gateValue] =>
    letTensor out : DefectFields.H3 := ∑ᵀ (i,j,l) over [flat[k] as x,gateValue] =>
      gateValue * x.re * δ[k,l+3*j+9*i];
    yieldTensors [out]

end AlpogeBuckmaster.Translation.VelocityHessian
