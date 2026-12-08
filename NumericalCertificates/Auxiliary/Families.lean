import NumericalCertificates.Auxiliary.Shared

set_option autoImplicit false

namespace NumericalCertificates.Auxiliary

open NumericalCertificates

/-- Impose a finite family of obligations on one witness. -/
def forEach {P : TensorTy} {ι : Type} (indices : List ι)
    (required : ι → List (Obligation P)) : List (Obligation P) :=
  indices.flatMap required

/-- Impose the same family on every index from zero to `n - 1`. -/
def forEachIndex {P : TensorTy} (n : Nat) (required : Fin n → List (Obligation P)) :
    List (Obligation P) :=
  forEach (List.finRange n) required

end NumericalCertificates.Auxiliary
