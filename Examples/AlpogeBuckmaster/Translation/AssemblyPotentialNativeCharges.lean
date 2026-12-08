import Translation.AssemblyPotentialRegion
import Translation.CellCalculusRecord

namespace AlpogeBuckmaster.Translation.AssemblyPotential
open Breakdown Breakdown.CertCell Breakdown.CellCert.CellAnalysis Assembly CellCalculus
open NumericalCertificates RealNode
open AssemblyElimination (weakTable)
open AssemblyRows (WeakMargins)
open CellCalculusRecord
open private marginTable from Translation.AssemblyRowFunctionalBudgets
open private gate gate_fin from Auxiliary.AssemblyEliminationChecks
noncomputable section

/-- Nonnegative finite entries pass the strict slack form of the weak test. -/
theorem weakMargins_of_nonneg {I : Type} [Fintype I] {f : I → ℝ} (h : ∀ i, 0 ≤ f i) :
    WeakMargins f := by
  intro xs pre
  cases xs with
  | cons ε rest =>
    cases rest
    have he : ∀ o, 0 < ε o := pre.1
    refine ⟨fun o => ?_, trivial⟩
    change 0 < ∑ u : Coord [Fintype.card I], ∑ v : Coord [],
      (marginTable f u + ε v) * gate (o 0).val (u 0).val
    rw [sumVector]
    let z : Coord [] := fun i => Fin.elim0 i
    have one (a : ℝ) (b : Fin (Fintype.card I)) :
        (∑ v : Coord [], (a + ε v) * gate (o 0).val b.val) = (a + ε z) * gate (o 0).val b.val := by
      exact Finset.sum_eq_single z (fun v _ ne => (ne (funext fun i => Fin.elim0 i)).elim) (by simp)
    simp_rw [show ∀ i : Fin (Fintype.card I), (vecCoord i) 0 = i from fun _ => rfl, one]
    let i : Fin (Fintype.card I) := o 0
    let term (j : Fin (Fintype.card I)) := (marginTable f (vecCoord j) + ε z) * gate i.val j.val
    have eq : (∑ j, term j) = term i := by
      apply Finset.sum_eq_single i
      · intro j _ ne
        simp only [term, gate_fin, ite_eq_right ne.symm, mul_zero]
      · simp
    change 0 < ∑ j, term j
    rw [eq]
    simp only [term, gate_fin, ite_true, mul_one]
    exact add_pos_of_nonneg_of_pos (h _) (he _)

variable {shift : RowShift.Layout n} (l : FiniteLayout P shift k) (w : Tensor P)
  (D : CellLayerData k C e m) (same : l.toLayout.mesh w = D.mesh)

private def rowValue (K : Fin D.mesh.count) (row : Fin (l.chargeRows + 1))
    (field : Fin 7) (p : ℝ × ℝ) : ℝ :=
  let B := D.mesh.box K
  EntryChargeData.fieldValue ((l.charges w).corners (K.cast (congrArg CellMesh.count same).symm))
    row field B.r₁ B.r₂ B.z₁ B.z₂ p

/-- Every physical test is required only for the finite rows of the original
charge table, including the row shared by the omitted labels. -/
structure RegionRows : Prop where
  strain : ∀ K row, ∀ p ∈ (D.mesh.box K).rect, ∀ σ θ (u : Space),
    WeakMargins (fun _ : Fin 1 => rowValue l w D same K row 0 p * ‖u‖ ^ 2 -
      inner ℝ (strainOf D.given σ (cylPoint p.1 θ p.2) u) u)
  mean : ∀ K row, ∀ p ∈ (D.mesh.box K).rect, ∀ u : Fin 3 → ℂ,
    WeakMargins (fun _ : Fin 1 => rowValue l w D same K row 1 p ^ 2 * (∑ b, ‖u b‖ ^ 2) -
      ∑ a : Fin 3, ‖∑ b : Fin 3, labelGrad D.azimuthOrder (0, 0)
        (vorticityGradOf D.givenHess) p (a, b) * u b‖ ^ 2)
  wave : ∀ K row, ∀ p ∈ (D.mesh.box K).rect, ∀ σ θ (u : Space),
    WeakMargins (fun _ : Fin 1 => rowValue l w D same K row 2 p * ‖u‖ -
      ‖vorticityGradOf D.givenHess σ (cylPoint p.1 θ p.2) u -
        CellMatField.frameMap θ (fun a b =>
          (labelGrad D.azimuthOrder (0, 0) (vorticityGradOf D.givenHess) p (a, b)).re) u‖)

private theorem box_at {M N : CellMesh} (same : M = N) (K : Fin N.count) :
    M.box (K.cast (congrArg CellMesh.count same).symm) = N.box K := by
  subst M
  rfl

/-- Carry the previously tested corner signs and shared length to the
rectangles of the same decoded mesh. -/
theorem RegionRows.checked (h : RegionRows l w D same) (mesh : IsCellMesh D.mesh)
    (bounds : (l.charges w).Checks (l.toLayout.mesh w).resolved) (mode : (l.charges w).ModeChecks) :
    RegionChecks (l.withCharges w D same) := by
  let d := l.charges w
  let row := EntryChargeData.classRow l.chargeKey
  let loc (K : Fin D.mesh.count) := K.cast (congrArg CellMesh.count same).symm
  have geom (K : Fin D.mesh.count) : IsCellBox ((l.toLayout.mesh w).box (loc K)) := by
    rw [box_at same K]
    exact mesh.box_valid K
  constructor
  · intro K ι p hp σ θ u
    exact h.strain K (row ι) p hp σ θ u
  · intro K ι p hp u
    exact h.mean K (row ι) p hp u
  · intro K ι p hp σ θ u
    exact h.wave K (row ι) p hp σ θ u
  · intro K ι p hp
    have hbox : (l.toLayout.mesh w).box (loc K) = D.mesh.box K := box_at same K
    change p ∈ (D.mesh.box K).rect at hp
    have inside : p ∈ ((l.toLayout.mesh w).box (loc K)).rect := hbox.symm ▸ hp
    have length := d.length_bounds (l.toLayout.mesh w) bounds (loc K) (geom K) ι inside
    rw [hbox] at length
    have pos := (inv_pos.mpr (d.cap_pos _ bounds (loc K))).trans_le length.1
    exact ⟨fun _ => pos,trivial⟩
  · intro K ι j p _
    apply weakMargins_of_nonneg
    intro _
    let ch := d.modeCharges (loc K) (D.mesh.box K)
    change 0 ≤ -(ch.length ι p - ch.length j p)^2
    have eq : ch.length ι p = ch.length j p := d.mode_length_common mode (loc K) (D.mesh.box K) ι j p
    simpa only [eq,sub_self,zero_pow (by decide : (2 : ℕ) ≠ 0),neg_zero] using (le_rfl : (0 : ℝ) ≤ 0)
  · intro K ι p hp
    have hbox : (l.toLayout.mesh w).box (loc K) = D.mesh.box K := box_at same K
    change p ∈ (D.mesh.box K).rect at hp
    have inside : p ∈ ((l.toLayout.mesh w).box (loc K)).rect := hbox.symm ▸ hp
    have nonneg := d.mode_charges_nonneg (l.toLayout.mesh w) bounds mode (loc K) (geom K) ι inside
    rw [hbox] at nonneg
    apply weakMargins_of_nonneg
    intro i
    fin_cases i
    · exact nonneg.1
    · exact nonneg.2

end
end AlpogeBuckmaster.Translation.AssemblyPotential
