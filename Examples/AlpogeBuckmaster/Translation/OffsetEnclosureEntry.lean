import Translation.OffsetEnclosure

namespace AlpogeBuckmaster.Translation.OffsetEnclosure
open NumericalCertificates Breakdown Breakdown.CertCell
open Breakdown.CertCell.GivenShape Breakdown.CellReduction.Instantiation
open ShiftEnclosure (vectorTensor)
noncomputable section

/-- A field evaluation can be passed directly to a pairing or exterior test. -/
theorem vectorTensor_asSpace (v : Tensor DefectFields.V3) :
    vectorTensor (DefectFields.asSpace v) = v := by
  funext u
  change v (vecCoord (u 0)) = v u
  congr 1
  funext j
  exact Fin.cases rfl (fun i => Fin.elim0 i) j

/-- The same Cartesian defect evaluator applies at an arbitrary parameter.
The pressure identification is the pressure shape entry's gradient equation. -/
theorem defect_at_parameter (d : ExtendedCertificateData k) (q : Fin k → ℝ)
    (p : ℝ → Space → ℝ) (t : ℝ) (y : Space)
    (hW : DifferentiableAt ℝ (d.profile q t) y)
    (hp : DifferentiableAt ℝ (p t) y)
    (hP : d.pressureGrad q t y =
      gradient (fun z => p t z - ‖d.profile q t z‖ ^ 2 / 2) y) :
    let a := DefectFields.centreInput (1 / d.period q) (d.multiplier q) d.actuator
      (d.profile q) (d.profileSecondDeriv q) p t y
    DefectFields.asSpace (((DefectFields.centre k).eval a).get .here) = d.defect q t y := by
  intro a
  rw [DefectFields.centre_matches (1 / d.period q) (d.multiplier q) d.actuator
    (d.profile q) (d.profileSecondDeriv q) p t y hW (a := a) rfl]
  unfold centreDefect timeDeriv ExtendedCertificateData.defect weakDefectField
  have grad : d.pressureGrad q t y =
      gradient (p t) y - gradient (fun z => ‖d.profile q t z‖ ^ 2 / 2) y := by
    rw [hP]
    ext i
    simp only [PiLp.sub_apply, DefectFields.gradient_coord]
    have kinetic : DifferentiableAt ℝ (fun z => ‖d.profile q t z‖ ^ 2 / 2) y := by
      simpa only [div_eq_mul_inv] using (hW.norm_sq (𝕜 := ℝ)).mul_const (2 : ℝ)⁻¹
    simpa only [sub_apply] using
      congrArg (fun A : Space →L[ℝ] ℝ => A (unitVector i)) (fderiv_fun_sub hp kinetic)
  rw [grad]
  abel

/-- The ball coefficients and both exterior charges are verified by the
pointwise and cost residuals. The paper data uses the same affine parameter
tables and assembled adjoint charges as the offset evaluator. -/
theorem offset_expansion_of_checks {C : Type} {nE nM : ℕ}
    (D : CellLayerData k C nE nM) (R : ProfileShapeEntry k) (Pr : PressureShapeEntry k)
    (Z : AdjointShapeEntry k) (O : OffsetExpansionEntry k) {n : ℕ} (hr : 0 < R.matchRadius)
    (centre : ∀ j ∈ D.cert.adjointSet, PairingChecks n R.matchRadius
      ((∑ l, D.cert.frame l j * O.multCentre l) - O.offsetCentre j) (O.centreErr j)
      (O.centreCoefficient D R Pr) (shapeInfoField Z.params (Z.field j)))
    (linear : ∀ j ∈ D.cert.adjointSet, ∀ i, PairingChecks n R.matchRadius
      ((∑ l, D.cert.frame l j * O.multTangent i l) - O.offsetLinear j i) (O.linearErr j i)
      (O.linearCoefficient D R Pr i) (shapeInfoField Z.params (Z.field j)))
    (quad : ∀ j ∈ D.cert.adjointSet, ∀ i l, i ≤ l → PairingChecks n R.matchRadius
      (-O.offsetQuad j i l) (O.quadErr j i l)
      (O.quadraticCoefficient R i l) (shapeInfoField Z.params (Z.field j)))
    (farDefect : TailChecks D.cert.params R.matchRadius O.farDefect (Offset.withOffsetData D.cert O).defect)
    (farAdjoint : ∀ j ∈ D.cert.adjointSet, TailChecks (Set.univ : Set Unit) R.matchRadius (O.farAdjoint j)
      (fun _ => shapeInfoField Z.params (Z.field j))) :
    IsOffsetExpansionEntry {D with cert := Offset.withOffsetData D.cert O} R Pr Z O := by
  apply Offset.offset_expansion_of_pairing_bounds D R Pr Z O
  · intro j hj
    convert (centre j hj).bound_pairing hr.le using 2
    ring
  · intro j hj i
    convert (linear j hj i).bound_pairing hr.le using 2
    ring
  · intro j hj i l hil
    simpa only [sub_neg_eq_add, add_comm] using (quad j hj i l hil).bound_pairing hr.le
  · exact farDefect.bound_nonneg
  · exact fun j hj => (farAdjoint j hj).bound_nonneg
  · exact fun q hq => farDefect.exterior_energy hr hq
  · exact fun j hj => (farAdjoint j hj).exterior_energy hr (Set.mem_univ ())

end
end AlpogeBuckmaster.Translation.OffsetEnclosure
