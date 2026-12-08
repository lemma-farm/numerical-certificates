import Certificate.AdjointDefectSecant

namespace AlpogeBuckmaster.Translation.AdjointDefectEnclosure
open NumericalCertificates RealNode

abbrev SecantQuery (P : TensorTy) := [P,R0,Vec 3,R0]

def moveAxis (b : Fin 3) (P : TensorTy) : TensorMap (SecantQuery P) [P,R0,Vec 3] :=
  tensorMap [w,σ,y,h] =>
    letTensor endpt : Vec 3 := ∑ᵀ (i) over [y[i] as z,h] => z + δ[i, .integer b.val]*h;
    yieldTensors [w,σ,endpt]

def secantColumns : TensorMap [Vec 3,Vec 3,Vec 3,Vec 3,R0] [Mat 3 3] :=
  tensorMap [base,x,y,z,h] =>
    letTensor cols : Mat 3 3 := ∑ᵀ (i,j) over [base[i] as u,x[i] as a,y[i] as b,z[i] as c,h] =>
      (δ[j,0]*(a-u)+δ[j,1]*(b-u)+δ[j,2]*(c-u))/h;
    yieldTensors [cols]

/-- The four samples use the same candidate and time. Only the spatial
argument is displaced to produce the three derivative columns. -/
def fieldSecants (field : TensorMap [P,R0,Vec 3] [Vec 3]) : TensorMap (SecantQuery P) [Mat 3 3] :=
  let base : TensorMap (SecantQuery P) [P,R0,Vec 3] := tensorMap [w,σ,y,_h] => yieldTensors [w,σ,y]
  let step : TensorMap (SecantQuery P) [R0] := tensorMap [_w,_σ,_y,h] => yieldTensors [h]
  ((((base.pipeMaps field).pairMaps ((moveAxis 0 P).pipeMaps field)).pairMaps
    (((moveAxis 1 P).pipeMaps field).pairMaps ((moveAxis 2 P).pipeMaps field))).pairMaps step).pipeMaps secantColumns

abbrev MarginQuery (P : TensorTy) := [P,R0,Vec 3,R0,R0,R0]

/-- The predicted matrix and the four value samples all read the same
packed candidate. This compares the prediction directly to the secants. -/
def pointSecantMargin (field : TensorMap [P,R0,Vec 3] [Vec 3])
    (predicted : TensorMap [P,R0,Vec 3] [Mat 3 3]) : TensorMap (MarginQuery P) [R0] :=
  let valueQuery : TensorMap (MarginQuery P) (SecantQuery P) :=
    tensorMap [w,σ,y,h,_cap,_ε] => yieldTensors [w,σ,y,h]
  let predictQuery : TensorMap (MarginQuery P) [P,R0,Vec 3] :=
    tensorMap [w,σ,y,_h,_cap,_ε] => yieldTensors [w,σ,y]
  let capQuery : TensorMap (MarginQuery P) [R0,R0] :=
    tensorMap [_w,_σ,_y,_h,cap,ε] => yieldTensors [cap,ε]
  ((predictQuery.pipeMaps predicted).pairMaps ((valueQuery.pipeMaps (fieldSecants field)).pairMaps capQuery)).pipeMaps
    secantMargin

end AlpogeBuckmaster.Translation.AdjointDefectEnclosure
