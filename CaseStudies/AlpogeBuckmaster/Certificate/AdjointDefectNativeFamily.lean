import Certificate.AdjointDefectSecantBundle

namespace AlpogeBuckmaster.Translation.AdjointDefectEnclosure

open NumericalCertificates RealNode

/-- All active adjoints use the same positive-slack and secant query. -/
def activeRowCertificate (active : Finset (Fin k))
    (row : Fin k → Region P (FullTests k)) : Certificate P (FullTests k) :=
  let premise : Region P (FullTests k) := ⟨[[],[],[]], tensorMap [_w,ε,_q,_σ,_y,h] =>
    letTensor gap : R0 := ∑ᵀ over [h] => 1-h;
    yieldTensors [ε,h,gap]⟩
  { premise := premise
    conclusion := (((List.finRange k).filter (· ∈ active)).map row).foldr Region.inter ⟨[], .ret .nil⟩ }

end AlpogeBuckmaster.Translation.AdjointDefectEnclosure
