import Translation.FirstJetDerivatives
import Translation.FieldClasses
import Translation.OriginShape

namespace AlpogeBuckmaster.Translation.ProfileField
open NumericalCertificates RealNode Breakdown Breakdown.CertCell.GivenShape ProfileKey
open Breakdown.CellCert.GivenFields (Spline heightRatio)
noncomputable section

/-- All spatial queries of the authors' chart are covered by the two mesh
certificates. Total division gives height ratio zero at the origin. -/
theorem space_in_chart (P : ShapeParams) (pos : 0 < P.chartLength) (y : Space) :
    chartCoord P y ∈ Set.Icc 0 1 ∧ heightRatio y ∈ Set.Icc (-1) 1 := by
  have den := add_pos_of_nonneg_of_pos (norm_nonneg y) pos
  have t : chartCoord P y ∈ Set.Icc 0 1 :=
    ⟨div_nonneg (norm_nonneg y) den.le, ((div_le_one den).2 (by linarith))⟩
  refine ⟨t,?_⟩
  by_cases hy : y = 0
  · subst y
    simp [heightRatio]
  · have h := norm_pos_iff.mpr hy
    have coord : |y 2| ≤ ‖y‖ := by simpa using PiLp.norm_apply_le y (2 : Fin 3)
    obtain ⟨lo,hi⟩ := abs_le.mp coord
    exact ⟨(le_div_iff₀ h).mpr (by simpa using lo), (div_le_one h).mpr hi⟩

/-- Compare the three entries of the actual point map on a packed tensor to
a paper spline at the physical chart coordinates. -/
def FirstJetAgrees (t x : JetSpline.Axis) (ht : 1 ≤ t.order) (hx : 1 ≤ x.order)
    (v : Tensor (JetSpline.Data t x)) (S : Spline) (r z : ℝ) : Prop :=
  let out := ((JetSpline.firstJet t x ht hx).eval (.cons v (.cons (fun _ => r)
    (.cons (fun _ => z) .nil)))).get .here
  out (vecCoord 0) = S.evalHalf r z ∧
    out (vecCoord 1) = deriv (fun u : ℝ => S.evalHalf u z) r ∧
    out (vecCoord 2) = deriv (fun u : ℝ => S.evalHalf r u) z

/-- Both radial and polar tables used at a nonaxisymmetric representative
read the spline looked up under that key in the common decoded field. -/
theorem nonaxis_firstJets (c : Chart) (pre post : List Member) (g : MeshLayout) (k : Key)
    (hm : k.azimuth ≠ 0) (hr : 2 ≤ g.radialT.order) (hp : 2 ≤ g.polarX.order)
    (w : (certificate c (pre++Member.nonaxis g k hm hr hp::post)).witness) (y : Space) :
    let rep := Member.nonaxis g k hm hr hp
    let rs := pre++rep::post
    let v := memberData c pre rep post w.val
    let J := (givenJets c rs w.val).data rep.paperKey
    let r := chartCoord (shapeParams c rs w.val) y
    let z := heightRatio y
    let s := layout c g
    FirstJetAgrees _ _ g.radialT_order g.radialX_order (block v (radial s) _) J.radial.toSpline r z ∧
      FirstJetAgrees _ _ g.polarT_order g.polarX_order (block v (polar s) _) J.polar.toSpline r z := by
  intro rep rs v J r z s
  dsimp only [J]
  rw [givenJets_at]
  let W := memberWitness c pre rep post w
  obtain ⟨a,b,ha,hb⟩ := nonaxis_mesh_blocks s k hm hr hp W
  obtain ⟨rt,zx⟩ := space_in_chart _ (shapeParams_valid c rs w).chartLength_pos y
  have h := JetSpline.firstJet_partials _ _ g.radialT_order g.radialX_order a r z rt zx
  have h' := JetSpline.firstJet_partials _ _ g.polarT_order g.polarX_order b r z rt zx
  rw [ha] at h
  rw [hb] at h'
  exact ⟨h,h'⟩

/-- The axisymmetric representative reads the stream and swirl from the
same certified field tensor as its chart and the paper key lookup. -/
theorem axis_firstJets (c : Chart) (pre post : List Member) (g : MeshLayout)
    (high : ℕ) (l j : ℤ) (ht : 2 ≤ g.radialT.order) (hx : 2 ≤ g.radialX.order)
    (w : (certificate c (pre++Member.axis g high l j ht hx::post)).witness) (y : Space) :
    let rep := Member.axis g high l j ht hx
    let rs := pre++rep::post
    let v := memberData c pre rep post w.val
    let J := (givenJets c rs w.val).data rep.paperKey
    let r := chartCoord (shapeParams c rs w.val) y
    let z := heightRatio y
    let s := layout c g
    FirstJetAgrees _ _ g.radialT_order g.radialX_order (block v (radial s) _) J.stream.toSpline r z ∧
      FirstJetAgrees _ _ g.polarT_order g.polarX_order (block v (polar s) _) J.swirl.toSpline r z := by
  intro rep rs v J r z s
  dsimp only [J]
  rw [givenJets_at]
  let W := memberWitness c pre rep post w
  obtain ⟨a,b,ha,hb⟩ := axis_mesh_blocks s c.originDegree l j c.wholeOrigin ht hx W
  obtain ⟨rt,zx⟩ := space_in_chart _ (shapeParams_valid c rs w).chartLength_pos y
  have h := JetSpline.firstJet_partials _ _ g.radialT_order g.radialX_order a r z rt zx
  have h' := JetSpline.firstJet_partials _ _ g.polarT_order g.polarX_order b r z rt zx
  rw [ha] at h
  rw [hb] at h'
  exact ⟨h,h'⟩

end
end AlpogeBuckmaster.Translation.ProfileField
