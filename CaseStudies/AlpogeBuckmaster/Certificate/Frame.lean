import Certificate.RealNode

namespace AlpogeBuckmaster.Translation.Frame
open NumericalCertificates RealNode

/-- The first plane contains the frame and the second its candidate right inverse. -/
abbrev Data (k : Nat) : TensorTy := ⟨.real, [2,k,k]⟩

def plane (w : Slot Γ (Data k)) (which : Fin 2) : Step Γ (Mat k k) :=
  ∑ᵀ (i,j) over [w[p,i,j]] => kronecker p (.integer which.val) * w

def product (a b : Slot Γ (Mat k k)) : Step Γ (Mat k k) :=
  ∑ᵀ (i,j) over [a[i,l], b[l,j]] => a * b

def errorSq (ab : Slot Γ (Mat k k)) : Step Γ R0 :=
  ∑ᵀ over [ab[i,j]] => (ab - kronecker i j)^2

def certificate (k : Nat) : Certificate (Data k) [R0] where
  premise := ⟨[[]], tensorMap [w, ε] => yieldTensors [ε]⟩
  conclusion := ⟨[[]], tensorMap [w, ε] =>
    letTensor a : Mat k k := plane w 0;
    letTensor b : Mat k k := plane w 1;
    letTensor ab : Mat k k := product a b;
    letTensor err : R0 := errorSq ab;
    letTensor residual : R0 := ∑ᵀ over [ε[], err[]] => ε - err;
    yieldTensors [residual]⟩

end AlpogeBuckmaster.Translation.Frame
