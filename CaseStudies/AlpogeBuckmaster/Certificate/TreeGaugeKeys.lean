import Certificate.RealNode

namespace AlpogeBuckmaster.Translation.TreeGauge
open NumericalCertificates RealNode

/-- Discrete gauge data indexed by a finite dictionary of skeleton keys. -/
structure Codes (classes keys : ℕ) where
  labels : Fin classes → ℤ × ℤ
  conjugate : Fin classes → Fin classes
  deleted : Fin classes → Fin keys
  incidence : Fin classes → Fin classes → ℤ
  inverse : Fin classes → Fin classes → ℚ

/-- Pressure flags come from the prescribed skeleton dictionary. All tests here
use integer or rational arithmetic. The moment equations are checked separately. -/
def codesPass (a : Codes classes keys) (pressureZero : Fin keys → Bool) : Bool :=
  decide (∀ c,
    (a.labels c).1 = 0 ∧
    a.conjugate (a.conjugate c) = c ∧
    a.labels (a.conjugate c) = -a.labels c ∧
    (a.labels c = 0 → a.conjugate c = c) ∧
    a.deleted (a.conjugate c) = a.deleted c ∧
    pressureZero (a.deleted c) = true) &&
  decide (∀ c e,
    (∑ j, a.inverse c j * (a.incidence j e : ℚ)) = (if c = e then 1 else 0) ∧
    (∑ j, (a.incidence c j : ℚ) * a.inverse j e) = (if c = e then 1 else 0) ∧
    a.inverse (a.conjugate c) (a.conjugate e) = a.inverse c e ∧
    (a.inverse c e = 0 ∨ a.labels c = a.labels e))

/-- A row geometry is strict at corners and on radial faces. All other
coordinates are nonnegative, with private coordinates contributing zero. -/
def geometry (rows : ℕ) : TensorMap [Flags rows,Vec rows,R0] [Vec rows] :=
  tensorMap [strict,coordinate,ε] =>
    letTensor ok : Vec rows := ∑ᵀ (i) over [strict[i] as a, coordinate[i] as x,ε] =>
      x + δ[a] * ε;
    yieldTensors [ok]

/-- A slaved variable is subject to the mode check only when it is a key
variable, with neither a cell coordinate nor a multiplier coordinate. -/
def modesPass (active : Fin width → Bool) (label : Fin width → ℤ)
    (mode : Fin width → Option ℤ) : Bool :=
  decide (∀ a, active a = true → mode a = some (label a))

end AlpogeBuckmaster.Translation.TreeGauge
