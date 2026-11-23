import Certificate.CompactField

namespace AlpogeBuckmaster.Translation.ProfileField
open NumericalCertificates RealNode

/-- Check the physical support radius at the common chart edge. The inputs
are the positive slack followed by the physical radius bound. -/
def radiusCheck (c : Chart) (rs : List CompactMember)
    (edge : Fin (Data c (rs.map CompactMember.rep)).shape.head!) :
    Region (Data c (rs.map CompactMember.rep)) [R0,R0] :=
  ⟨[[]],tensorMap [w,ε,H] =>
    letTensor L : R0 := ShiftEnclosure.readAt w 0;
    letTensor e : R0 := ShiftEnclosure.readAt w edge.val;
    letTensor margin : R0 := ∑ᵀ over [H,e,L,ε] => H*(1-e)-L*e+ε;
    yieldTensors [margin]⟩

end AlpogeBuckmaster.Translation.ProfileField
