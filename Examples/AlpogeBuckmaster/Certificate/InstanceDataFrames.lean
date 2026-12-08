import Certificate.CellRows

namespace AlpogeBuckmaster.Translation.InstanceData
open NumericalCertificates ComplexNode

/-- Each affine frame has one coefficient per parameter and a final constant. -/
abbrev FrameLayout (width k n : ℕ) := Fin n → Fin (k+1) → Fin width

def framePair (a b : Fin width) : Region (CVec width) [R0] :=
  ⟨[[]], tensorMap [w,ε] =>
    letTensor u : R0 := CellRows.endpoint w a;
    letTensor v : R0 := CellRows.endpoint w b;
    letTensor margin : R0 := ∑ᵀ over [u,v,ε] => ε - |u+v|;
    yieldTensors [margin]⟩

def framePairs (f : FrameLayout width k n) (mirror : Equiv.Perm (Fin n)) :
    List (Region (CVec width) [R0]) :=
  (List.finRange n).flatMap fun i =>
    (List.finRange (k+1)).map fun j => framePair (f i j) (f (mirror i) j)

/-- Comparing pairs of affine coefficients checks the frame reflection law
throughout the parameter space. -/
def frameCertificate (f : FrameLayout width k n) (mirror : Equiv.Perm (Fin n)) :
    Certificate (CVec width) [R0] where
  premise := ⟨[[]], tensorMap [_w,ε] => yieldTensors [ε]⟩
  conclusion := (framePairs f mirror).foldr Region.inter ⟨[], .ret .nil⟩

end AlpogeBuckmaster.Translation.InstanceData
