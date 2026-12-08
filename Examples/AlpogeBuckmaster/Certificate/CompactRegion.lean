import Certificate.CompactJet
import Certificate.ShiftEnclosure

namespace AlpogeBuckmaster.Translation.JetSpline
open NumericalCertificates RealNode

/-- Impose compact support on a jet block in a larger candidate. Every
component of an actuator or pin generator can point to the same edge slot
while choosing its own grid and cutoff index. -/
def compactAt (t x : Axis) (cut : Fin t.cells) (offset : ℕ) (edge : Fin m)
    (_fits : offset+(Data t x).shape.head! ≤ m) :
    Certificate (Vec m) [R0] where
  premise := ⟨[[]],tensorMap [_w,ε] => yieldTensors [ε]⟩
  conclusion :=
    let align : Region (Vec m) [R0] := ⟨[[]],tensorMap [w,ε] =>
      letTensor knot : R0 := ShiftEnclosure.readAt w (offset+cut.val);
      letTensor target : R0 := ShiftEnclosure.readAt w edge.val;
      letTensor eqEdge : R0 := ∑ᵀ over [knot,target,ε] => ε-|knot-target|;
      yieldTensors [eqEdge]⟩
    Region.inter (ProfileKey.onBlock offset (compactTail t x cut)) align

/-- Positive chart length and the physical support-radius inequality in
the authors' actuator support check. All three scalars live in the same
candidate as the jet coefficients. -/
def withinRadius (t x : Axis) (cut : Fin t.cells) (offset : ℕ) (edge length radius : Fin m)
    (fits : offset+(Data t x).shape.head! ≤ m) : Certificate (Vec m) [R0] where
  premise := (compactAt t x cut offset edge fits).premise
  conclusion := Region.inter (compactAt t x cut offset edge fits).conclusion
    ⟨[[],[]],tensorMap [w,ε] =>
      letTensor L : R0 := ShiftEnclosure.readAt w length.val;
      letTensor e : R0 := ShiftEnclosure.readAt w edge.val;
      letTensor H : R0 := ShiftEnclosure.readAt w radius.val;
      letTensor margin : R0 := ∑ᵀ over [H,e,L,ε] => H*(1-e)-L*e+ε;
      yieldTensors [L,margin]⟩

end AlpogeBuckmaster.Translation.JetSpline
