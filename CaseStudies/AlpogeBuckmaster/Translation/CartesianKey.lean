import Certificate.ProfileKey
import NumericalCertificates.Auxiliary
import PaperDefinitions

namespace AlpogeBuckmaster.Translation.ProfileKey
open NumericalCertificates RealNode Breakdown
open Breakdown.CellCert.GivenFields
open private cartesian from Certificate.ProfileKey

/-- Reconstruct the physical Cartesian vector from the radial, polar and
azimuthal coefficients. The frame formulas also hold at the origin. -/
theorem cartesian_eval (ur up az phase : ℂ) (y : Space) (i : Fin 3) :
    let env := Tuple.cons (F := Tensor) (a := C0) (fun _ => ur)
      (.cons (a := C0) (fun _ => up) (.cons (a := C0) (fun _ => az)
      (.cons (a := C0) (fun _ => phase) (.cons (a := R0) (fun _ => heightRatio y)
      (.cons (a := Vec 3) (fun j => y (j 0)) (.cons (a := R0) (fun _ => ‖y‖) .nil))))))
    (cartesian.eval env).get .here (vecCoord i) =
      phase * (ur * (radialVec y i : ℂ) + up * (polarVecQ y i : ℂ) + az * (azimVecQ y i : ℂ)) := by
  intro env
  let gate (a b : ℤ) : ℝ := ((if a-b=0 then 1 else 0 : ℤ) : ℝ)
  let x := heightRatio y
  let r := ‖y‖
  change (∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [], ∑ j : Coord [3],
    ∑ _ : Coord [], ∑ _ : Coord [], phase * (
      ur * ((gate i.val (j 0).val * y (j 0) / r : ℝ) : ℂ) +
      up * (((1-gate i.val 2)*gate i.val (j 0).val*x*y (j 0)/r -
        gate i.val 2*gate (j 0).val 0*(1-x^2) : ℝ) : ℂ) +
      az * (((gate i.val 1*gate (j 0).val 0-gate i.val 0*gate (j 0).val 1)*y (j 0)/r : ℝ) : ℂ))) = _
  have single (z : ℂ) : (∑ _ : Coord [], z) = z := by simp [Coord]
  simp only [single, sumVector, Fin.sum_univ_three]
  have c0 (h : 0 < 3) : y ⟨0,h⟩ = y 0 := rfl
  have c1 (h : 1 < 3) : y ⟨1,h⟩ = y 1 := rfl
  have c2 (h : 2 < 3) : y ⟨2,h⟩ = y 2 := rfl
  fin_cases i <;> norm_num [gate, x, r, vecCoord, radialVec, polarVecQ, azimVecQ, qOf, c0, c1, c2] <;> ring

end AlpogeBuckmaster.Translation.ProfileKey
