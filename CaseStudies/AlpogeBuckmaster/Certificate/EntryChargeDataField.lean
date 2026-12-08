import Certificate.RealNode

namespace AlpogeBuckmaster.Translation.EntryChargeData
open NumericalCertificates

/-- Class, charge field, and corner. Corners are low-low, low-high,
high-low, and high-high, with radius as the first coordinate. -/
abbrev CornerTable (classes : Nat) : TensorTy := ⟨.real, [classes,7,4]⟩

/-- Bilinear interpolation using the four physical box endpoints. -/
def fieldMap (classes : Nat) (row : Fin classes) (col : Fin 7) :
    TensorMap [CornerTable classes, R0, R0, R0, R0, R0, R0] [R0] :=
  tensorMap [a, loR, hiR, loZ, hiZ, r, z] =>
    letTensor s : R0 := ∑ᵀ over [loR, hiR, r] => (r-loR)/(hiR-loR);
    letTensor t : R0 := ∑ᵀ over [loZ, hiZ, z] => (z-loZ)/(hiZ-loZ);
    letTensor value : R0 := ∑ᵀ over [a[i,j,k] as c, s, t] =>
      δ[i, .integer row.val] * δ[j, .integer col.val] *
        (δ[k, 0] * (1-s) * (1-t) + δ[k, 1] * (1-s) * t +
          δ[k, 2] * s * (1-t) + δ[k, 3] * s * t) * c;
    yieldTensors [value]

end AlpogeBuckmaster.Translation.EntryChargeData
