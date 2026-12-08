import Certificate.ChartBoundEvaluation
import Certificate.WeightEnclosureScalarEvaluation
import Certificate.JetSelected
import Batteries.Tactic.OpenPrivate

namespace AlpogeBuckmaster.Translation.WeightEnclosure
open NumericalCertificates RealNode ComplexNode
open private boundQuery ChartQuery from Certificate.ChartBoundEvaluation

abbrev ShareQuery (width : ℕ) := [CVec width,Vec 3,Flags 2]

private def sharePoint : TensorMap (ShareQuery width) [CVec width,Vec 3] :=
  tensorMap [w,y,_label] => yieldTensors [w,y]

private def shareLabel : TensorMap (ShareQuery width) [Flags 2] :=
  tensorMap [_w,_y,label] => yieldTensors [label]

private def positiveFlag (a : Expr V .real) : Expr V .real := (|a| + a)/(2*|a|)

private def stepCombine (decay : ℤ) : TensorMap [R0,R0,R0,R0] [R0] :=
  tensorMap [z,t,upper,lower] =>
    letTensor out : R0 := ∑ᵀ over [z,t,upper,lower] =>
      let up := JetSpline.nonnegativeSide z
      boundPower (1-t) decay * (up*upper+(1-up)*lower);
    yieldTensors [out]

/-- Evaluate a step field with the upper table used on the equatorial plane. -/
def chartStepInput (length : Fin width) (b : StepBlock width) :
    TensorMap [CVec width,Vec 3] [R0] :=
  let upper : TensorMap (ChartQuery b) _ :=
    tensorMap [tk,xk,u,_l,_r,_z,t,x,_negX,_o] => yieldTensors [tk,xk,u,t,x]
  let lower : TensorMap (ChartQuery b) _ :=
    tensorMap [tk,xk,_u,l,_r,_z,t,_x,negX,_o] => yieldTensors [tk,xk,l,t,negX]
  let scalars : TensorMap (ChartQuery b) [R0,R0] :=
    tensorMap [_tk,_xk,_u,_l,_r,z,t,_x,_negX,_o] => yieldTensors [z,t]
  let lookup := stepLookup b.radial b.transverse
  let header : ChartBoundLayout width := ⟨b,0,length⟩
  (boundQuery length header).pipeMaps <| (scalars.pairMaps ((upper.pipeMaps lookup).pairMaps
    (lower.pipeMaps lookup))).pipeMaps (stepCombine b.decay)

private def labelGate (a b : Expr V .int) (l : Label) : Expr V .real :=
  δ[a,.integer l.1]*δ[b,.integer l.2]

private def memberFlag (a b : Expr V .int) : List Label → Expr V .real
  | [] => 0
  | l::ls =>
    let hit := labelGate a b l
    hit+(1-hit)*memberFlag a b ls

private def signedFlag (pieces : List Label) (a b : Expr V .int) : Expr V .real :=
  let plus := memberFlag a b pieces
  let minus := memberFlag (-a) (-b) pieces
  plus+(1-plus)*minus

private def outwardFlag (pieces : List Label) (β : Label) (a b : Expr V .int) : Expr V .real :=
  (1-memberFlag a b pieces)*memberFlag (a+.integer β.1) (b+.integer β.2) pieces +
    (1-memberFlag (-a) (-b) pieces)*memberFlag (-a+.integer β.1) (-b+.integer β.2) pieces

private def signedMemberMap (pieces : List Label) : TensorMap [Flags 2] [R0] :=
  tensorMap [label] =>
    letTensor out : R0 := ∑ᵀ over [label[i] as a,label[j] as b] =>
      δ[i,0]*δ[j,1]*signedFlag pieces a b;
    yieldTensors [out]

private def outwardMaskMap (pieces : List Label) (β : Label) : TensorMap [Flags 2] [R0] :=
  tensorMap [label] =>
    letTensor out : R0 := ∑ᵀ over [label[i] as a,label[j] as b] =>
      δ[i,0]*δ[j,1]*outwardFlag pieces β a b;
    yieldTensors [out]

private def scalarProduct : TensorMap [R0,R0] [R0] :=
  tensorMap [a,b] =>
    letTensor out : R0 := ∑ᵀ over [a,b] => a*b;
    yieldTensors [out]

private def scalarSum : TensorMap [R0,R0] [R0] :=
  tensorMap [a,b] =>
    letTensor out : R0 := ∑ᵀ over [a,b] => a+b;
    yieldTensors [out]

private def sumShareMaps : List (TensorMap Γ [R0]) → TensorMap Γ [R0]
  | [] => .bind ((∑ᵀ over [] => 0) : Step Γ R0) (.ret (.cons .here .nil))
  | x::xs => (x.pairMaps (sumShareMaps xs)).pipeMaps scalarSum

private def outwardTerm (length : Fin width) (b : BoundLayout width e m)
    (pieces : List Label) (β : Label) : TensorMap (ShareQuery width) [R0] :=
  match b.harmonics.find? (fun row => row.label == β) with
  | none => sumShareMaps []
  | some row => ((sharePoint.pipeMaps (chartBoundInput length row.velocity)).pairMaps
      (shareLabel.pipeMaps (outwardMaskMap pieces β))).pipeMaps scalarProduct

/-- Iterate over distinct harmonic labels with the first matching packed amplitude. -/
def packedOutwardMap (length : Fin width) (b : BoundLayout width e m)
    (pieces : List Label) : TensorMap (ShareQuery width) [R0] :=
  sumShareMaps ((b.harmonics.map HarmonicLayout.label).dedup.map (outwardTerm length b pieces))

private def shareCombine : TensorMap [R0,R0,R0,R0,R0,R0,R0] [R0] :=
  tensorMap [weight,gradient,share1,share2,scale,memberFlag,outward] =>
    letTensor out : R0 := ∑ᵀ over [weight,gradient,share1,share2,scale,memberFlag,outward] =>
      share1*memberFlag*positiveFlag (weight+gradient) +
        share2*positiveFlag weight*outward/scale;
    yieldTensors [out]

private def sharePieceMap (length : Fin width) (a : EpsLayout width) (b : BoundLayout width e m)
    (gradient : TensorMap [CVec width,Vec 3] [R0]) : TensorMap (ShareQuery width) [R0] :=
  let value := sharePoint.pipeMaps (chartScalarInput length a.weight 1)
  let grad := sharePoint.pipeMaps gradient
  let share1 := sharePoint.pipeMaps (chartStepInput length a.share1)
  let share2 := sharePoint.pipeMaps (chartStepInput length a.share2)
  let scale := sharePoint.pipeMaps (chartStepInput length a.scale)
  let mask := shareLabel.pipeMaps (signedMemberMap a.modeList)
  let outward := packedOutwardMap length b a.modeList
  (value.pairMaps (grad.pairMaps (share1.pairMaps (share2.pairMaps
    (scale.pairMaps (mask.pairMaps outward)))))).pipeMaps shareCombine

/-- Compile the share formula with one gradient majorant map per epsilon piece. -/
def packedShareMap (s : Layout width c e m) (b : BoundLayout width e m)
    (gradient : Fin e → TensorMap [CVec width,Vec 3] [R0]) : TensorMap (ShareQuery width) [R0] :=
  sumShareMaps ((List.finRange e).map fun i => sharePieceMap s.length (s.eps i) b (gradient i))

end AlpogeBuckmaster.Translation.WeightEnclosure
