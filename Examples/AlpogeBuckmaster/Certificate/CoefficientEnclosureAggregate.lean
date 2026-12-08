import Certificate.CoefficientEnclosure

namespace AlpogeBuckmaster.Translation.CoefficientEnclosure
open NumericalCertificates RealNode

abbrev CoefficientGlobals := [R0,R0,R0,R0,R0,R0]
abbrev CoefficientOutputs := [R0,R0,R0,R0,R0]

private abbrev EpsRows := [R0,R0,R0,R0,R0]
private abbrev MuRows := [R0,R0,R0]

private def zeroEps (Γ : List TensorTy) : TensorMap Γ EpsRows :=
  TensorMap.bind (t := R0) (∑ᵀ over [] => 0) (.ret (.cons .here (.cons .here
    (.cons .here (.cons .here (.cons .here .nil))))))

private def zeroMu (Γ : List TensorTy) : TensorMap Γ MuRows :=
  TensorMap.bind (t := R0) (∑ᵀ over [] => 0) (.ret (.cons .here (.cons .here (.cons .here .nil))))

private def addEps : TensorMap (EpsRows ++ EpsRows) EpsRows :=
  tensorMap [s₁,g₁,c₁,d₁,v₁,s₂,g₂,c₂,d₂,v₂] =>
    letTensor s : R0 := ∑ᵀ over [s₁,s₂] => s₁+s₂;
    letTensor g : R0 := ∑ᵀ over [g₁,g₂] => g₁+g₂;
    letTensor c : R0 := ∑ᵀ over [c₁,c₂] => c₁+c₂;
    letTensor d : R0 := ∑ᵀ over [d₁,d₂] => d₁+d₂;
    letTensor v : R0 := ∑ᵀ over [v₁,v₂] => v₁+v₂;
    yieldTensors [s,g,c,d,v]

private def addMu : TensorMap (MuRows ++ MuRows) MuRows :=
  tensorMap [d₁,g₁,v₁,d₂,g₂,v₂] =>
    letTensor d : R0 := ∑ᵀ over [d₁,d₂] => d₁+d₂;
    letTensor g : R0 := ∑ᵀ over [g₁,g₂] => g₁+g₂;
    letTensor v : R0 := ∑ᵀ over [v₁,v₂] => v₁+v₂;
    yieldTensors [d,g,v]

private def foldRows (zero : TensorMap Γ rows) (add : TensorMap (rows ++ rows) rows) :
    (n : ℕ) → (Fin n → TensorMap Γ rows) → TensorMap Γ rows
  | 0, _ => zero
  | n+1, programs =>
    ((programs 0).pairMaps (foldRows zero add n (fun i => programs i.succ))).pipeMaps add

private def combineRows : TensorMap (CoefficientGlobals ++ EpsRows ++ MuRows) CoefficientOutputs :=
  tensorMap [convD,convZ,hessD,hessZ,c,weight,share,curlGain,curlLoss,epsStrain,epsVelocity,
      muStrain,muGain,muLoss] =>
    letTensor hess : R0 := ∑ᵀ over [convD,c] => convD-c;
    letTensor curlHess : R0 := ∑ᵀ over [share,convD] => 1-share-convD;
    letTensor curl : R0 := ∑ᵀ over [curlGain,curlLoss,convZ] => 1/4+curlGain-curlLoss-convZ;
    letTensor strain : R0 := ∑ᵀ over [convZ,hessD,c,weight,epsStrain,muStrain] =>
      convZ-hessD-c*weight-epsStrain-muStrain;
    letTensor velocity : R0 := ∑ᵀ over [hessZ,epsVelocity,muGain,muLoss] =>
      -hessZ-epsVelocity+muGain-muLoss;
    yieldTensors [hess,curlHess,curl,strain,velocity]

/-- Combine the independently sampled epsilon and mu pieces in paper coefficient order. -/
def coefficientMap (eps : Fin nE → TensorMap Γ EpsArgs) (mu : Fin nM → TensorMap Γ MuArgs)
    (globals : TensorMap Γ CoefficientGlobals) : TensorMap Γ CoefficientOutputs :=
  let totalEps := foldRows (zeroEps Γ) addEps nE (fun i => (eps i).pipeMaps epsProgram)
  let totalMu := foldRows (zeroMu Γ) addMu nM (fun i => (mu i).pipeMaps muProgram)
  (globals.pairMaps (totalEps.pairMaps totalMu)).pipeMaps combineRows

end AlpogeBuckmaster.Translation.CoefficientEnclosure
