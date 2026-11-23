import Auxiliary.OffsetAffine
import Auxiliary.OffsetSum
import Translation.Bridge

namespace AlpogeBuckmaster.Translation.Offset
open NumericalCertificates RealNode Breakdown Breakdown.CellReduction.Instantiation
open Breakdown.CertCell Breakdown.CertCell.GivenShape Breakdown.CellLayerSystem
open private flag from Auxiliary.ParameterDomain
noncomputable section

def affineAt (O : OffsetExpansionEntry k) (q : Fin k → ℝ) : Tuple Tensor [R0, Vec k] :=
  (affine k).eval (affineArguments q O.freqCentre O.freqTangent O.multCentre O.multTangent)

def withOffsetData (d : ExtendedCertificateData k) (O : OffsetExpansionEntry k) :
    ExtendedCertificateData k :=
  {d with
    period := fun q => ((affineAt O q).get .here (fun i => Fin.elim0 i))⁻¹
    multiplier := fun q j => (affineAt O q).get (.next .here) (vecCoord j)
    adjointOffset := fun j => ((sum k).eval (sumArguments d O)).get .here (vecCoord j)}

theorem period_eq (d : ExtendedCertificateData k) (O : OffsetExpansionEntry k)
    (q : Fin k → ℝ) :
    1 / (withOffsetData d O).period q = O.freqCentre + ∑ i, q i * O.freqTangent i := by
  simp only [withOffsetData, one_div, inv_inv, affineAt, affine_frequency]

theorem multiplier_eq (d : ExtendedCertificateData k) (O : OffsetExpansionEntry k)
    (q : Fin k → ℝ) (j : Fin k) :
    (withOffsetData d O).multiplier q j = O.multCentre j + ∑ i, q i * O.multTangent i j :=
  affine_multiplier _ _ _ _ _ _

theorem offset_eq (d : ExtendedCertificateData k) (O : OffsetExpansionEntry k) (j : Fin k) :
    (withOffsetData d O).adjointOffset j = offsetSum (withOffsetData d O) O j := by
  conv_lhs => simp only [withOffsetData]
  rewrite [offsetSum_eval]
  cases d
  rfl

/-- Test the affine multiplier at the very point used in the stiff square sum. -/
def projectedStiffOffset (d : ExtendedCertificateData k) (O : OffsetExpansionEntry k)
    (z : Fin k → ℝ) (ε : ℝ) : Tuple Tensor [R0] :=
  let q (i : Fin k) := ((Parameters.project k).eval
    (Parameters.arguments d.adjointSet d.radius d.scale d.stiffRadius z)).get .here (vecCoord i)
  (Parameters.stiffOffset k).eval
    (Parameters.stiffOffsetArguments (fun u => flag d.adjointSet (u 0))
      (fun u => d.frame (u 0) (u 1)) ((withOffsetData d O).multiplier q) d.scale q d.stiffOffset ε)

private theorem scalarPositive_iff (v : Tuple Tensor [R0]) :
    allPositive [[]] v ↔ ∀ o, 0 < v.get .here o := by
  cases v with | cons _ _ => simp [allPositive, Tuple.get]

/-- The unrestricted tests are equivalent to the paper's stiff-offset clause
for the decoded affine multiplier on the closed parameter domain. -/
theorem stiff_offset_iff (d : ExtendedCertificateData k) (O : OffsetExpansionEntry k)
    (hb : 0 ≤ d.stiffRadius) (hr : ∀ i ∈ d.adjointSet, 0 ≤ d.radius i)
    (hs : ∀ i ∉ d.adjointSet, d.scale i ≠ 0) :
    (∀ z ε, 0 < ε → allPositive [[]] (projectedStiffOffset d O z ε)) ↔
      ∀ q ∈ (withOffsetData d O).params, Real.sqrt (∑ j ∈ d.adjointSetᶜ,
        (∑ i, d.frame i j * (withOffsetData d O).multiplier q i - d.scale j * q j)^2) ≤ d.stiffOffset := by
  rw [← forall_project_iff (withOffsetData d O) hb hr hs]
  apply forall_congr'
  intro z
  let q (i : Fin k) := ((Parameters.project k).eval
    (Parameters.arguments d.adjointSet d.radius d.scale d.stiffRadius z)).get .here (vecCoord i)
  let sq := ∑ j ∈ d.adjointSetᶜ,
    (∑ i, d.frame i j * (withOffsetData d O).multiplier q i - d.scale j * q j)^2
  change _ ↔ Real.sqrt sq ≤ d.stiffOffset
  have eval (ε : ℝ) (o : Coord []) :
      (projectedStiffOffset d O z ε).get .here o = d.stiffOffset - Real.sqrt sq + ε := by
    unfold projectedStiffOffset
    rw [Parameters.stiffOffset_eval, Parameters.adjointSet_flag]
    rfl
  rw [← sub_nonneg, nonnegative_iff_positive_slack]
  simp only [scalarPositive_iff, eval]
  constructor
  · intro pass ε hε
    exact pass ε hε (fun i => Fin.elim0 i)
  · intro pass ε hε _
    exact pass ε hε

/-- The offset tables determine the period, multiplier and charge in the paper
entry. The pairing enclosures and exterior energy estimates supply its remaining fields. -/
theorem offset_expansion_of_pairing_bounds {C : Type} {nE nM : ℕ}
    (D : CellLayerData k C nE nM) (R : ProfileShapeEntry k) (Pr : PressureShapeEntry k)
    (Z : AdjointShapeEntry k) (O : OffsetExpansionEntry k)
    (centre : ∀ j ∈ D.cert.adjointSet, |O.offsetCentre j -
      ((∑ l, D.cert.frame l j * O.multCentre l) -
        ballPairing R.matchRadius (O.centreCoefficient D R Pr) (shapeInfoField Z.params (Z.field j)))| ≤
      O.centreErr j)
    (linear : ∀ j ∈ D.cert.adjointSet, ∀ i, |O.offsetLinear j i -
      ((∑ l, D.cert.frame l j * O.multTangent i l) -
        ballPairing R.matchRadius (O.linearCoefficient D R Pr i) (shapeInfoField Z.params (Z.field j)))| ≤
      O.linearErr j i)
    (quad : ∀ j ∈ D.cert.adjointSet, ∀ i l, i ≤ l → |O.offsetQuad j i l +
      ballPairing R.matchRadius (O.quadraticCoefficient R i l) (shapeInfoField Z.params (Z.field j))| ≤
      O.quadErr j i l)
    (farDefect_nonneg : 0 ≤ O.farDefect)
    (farAdjoint_nonneg : ∀ j ∈ D.cert.adjointSet, 0 ≤ O.farAdjoint j)
    (far_defect : ∀ q ∈ D.cert.params, periodLIntegral
      (fun σ y => if R.matchRadius < ‖y‖ then ‖(withOffsetData D.cert O).defect q σ y‖ ^ 2 else 0) ≤
        ENNReal.ofReal (O.farDefect ^ 2))
    (far_adjoint : ∀ j ∈ D.cert.adjointSet, periodLIntegral
      (fun σ y => if R.matchRadius < ‖y‖ then ‖shapeInfoField Z.params (Z.field j) σ y‖ ^ 2 else 0) ≤
        ENNReal.ofReal (O.farAdjoint j ^ 2)) :
    IsOffsetExpansionEntry {D with cert := withOffsetData D.cert O} R Pr Z O where
  period_eq q _ := period_eq D.cert O q
  multiplier_eq q _ := multiplier_eq D.cert O q
  centre_close := centre
  linear_close := linear
  quad_close := quad
  farDefect_nonneg := farDefect_nonneg
  farAdjoint_nonneg := farAdjoint_nonneg
  far_defect := far_defect
  far_adjoint := far_adjoint
  offset_eq j _ := offset_eq D.cert O j

end
end AlpogeBuckmaster.Translation.Offset
