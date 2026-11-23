import Translation.ActuatorSupport
import Translation.JetCellSelection

namespace AlpogeBuckmaster.Translation.ActuatorEnergy
open Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape
open Breakdown.CellCert.GivenFields
open Filter Set
open scoped Topology

noncomputable section

private theorem selected_radial_edge (l : List ℝ) (hs : l.Pairwise (· < ·))
    (h₀ : l.head? = some 0) (h₁ : l.getLast? = some 1) {e t : ℝ}
    (edge : e ∈ l) (ht : t ∈ Icc 0 1) (he : e < t) :
    e ≤ l.getD (cellIndex l t) 1 := by
  cases l with
  | nil => simp at h₀
  | cons a rest =>
    cases rest with
    | nil => simp_all
    | cons b rest =>
      let g : Fin ((a :: b :: rest).length) → ℝ := fun i => (a :: b :: rest)[i.val]
      have eq : List.ofFn g = a :: b :: rest := List.ofFn_getElem
      have mono : StrictMono g := List.pairwise_ofFn.mp (eq.symm ▸ hs)
      have lo : g 0 ≤ t := by simpa [g, show a = 0 by simpa using h₀] using ht.1
      have hi : t ≤ g (Fin.last _) := by
        have last : (List.ofFn g).getLast? = some 1 := eq.symm ▸ h₁
        rw [List.ofFn_succ_last] at last
        have last' : g (Fin.last _) = 1 := by
          simpa only [List.getLast?_append, List.getLast?_singleton, Option.some_or,
            Option.some.injEq] using last
        exact last' ▸ ht.2
      obtain ⟨i, idx, _, right⟩ := JetSpline.cellIndex_bracket g mono t lo hi
      obtain ⟨j, hj⟩ := List.mem_ofFn.mp (eq.symm ▸ edge)
      have hji : j ≤ i.castSucc := by
        by_contra! hh
        have hs : i.succ ≤ j := by
          show i.val + 1 ≤ j.val
          exact Nat.succ_le_iff.mpr hh
        exact (he.trans_le (right.trans (mono.monotone hs))).not_ge hj.le
      rw [eq] at idx
      rw [idx, List.getD_eq_getElem _ _ i.castSucc.isLt]
      exact hj ▸ mono.monotone hji

private theorem evalHalf_zero {S : Spline} {e t : ℝ}
    (mesh : IsFullMesh S.mesh) (hz : S.VanishesFrom e)
    (ht : t ∈ Icc 0 1) (he : e < t) (edge : e ∈ S.mesh.tBreaks) (x : ℝ) : S.evalHalf t x = 0 := by
  unfold Spline.evalHalf
  rw [hz _ _ (selected_radial_edge _ mesh.t_sorted mesh.t_first mesh.t_last edge ht he), map_zero]

private theorem shiftedScale_zero {P : ShapeParams} {κ : ℤ} {f : ℝ → ℝ → ℂ}
    {e t x : ℝ} (ht : t ∈ Ioo e 1) (hf : ∀ u ∈ Ioo e 1, f u x = 0) :
    shiftedScale P κ f t x = 0 := by
  have hlocal : (fun u => f u x) =ᶠ[𝓝 t] (fun _ => (0 : ℂ)) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
    exact hf u hu
  simp [shiftedScale, radialScale, hlocal.deriv_eq, hf t ht]

private theorem keyVector_zero {P : ShapeParams} {D : TimeFieldData} {e : ℝ}
    (hD : IsCompactTimeFieldData e D) (hEdge : HasEdgeBreak e D) (y : Space)
    (ht : chartCoord P y ∈ Ioo (max 0 e) 1) (σ : ℝ) (κ : FieldKey) (hk : κ ∈ D.keys) :
    keyVector P κ (D.amp κ) σ y = 0 := by
  let t := chartCoord P y
  let x := heightRatio y
  let A := D.amp κ
  have zero (S : Spline) (mesh : IsFullMesh S.mesh) (hv : S.VanishesFrom e)
      (edge : e ∈ S.mesh.tBreaks) :
      ∀ u ∈ Ioo (max 0 e) 1, ∀ v, S.evalHalf u v = 0 := by
    intro u hu v
    exact evalHalf_zero mesh hv ⟨(le_max_left 0 e).trans hu.1.le, hu.2.le⟩
      ((le_max_right 0 e).trans_lt hu.1) edge v
  have comps : reducedComps P κ A t x = 0 := by
    by_cases ha : κ.label.1 = 0
    · obtain ⟨hstream, hswirl⟩ := hD.typeTwo_vanish κ hk ha
      obtain ⟨hsEdge, hwEdge⟩ := (hEdge κ hk).2 ha
      have hcoef : A.axisCoef = 0 := hD.axisCoef_zero κ hk ha
      have hst (u : ℝ) (hu : u ∈ Ioo (max 0 e) 1) (v : ℝ) : streamValue P A u v = 0 := by
        rw [streamValue, hcoef, zero_mul, zero_add]
        exact zero A.stream (hD.field.stream_class κ hk ha).mesh hstream hsEdge u hu v
      have hsw := zero A.swirl (hD.field.swirl_class κ hk ha).mesh hswirl hwEdge t ht x
      have hder : heightDeriv (fun u v => polarFactor v * streamValue P A u v) t x = 0 := by
        have eq : (fun v => polarFactor v * streamValue P A t v) = fun _ => (0 : ℂ) :=
          funext fun v => by rw [hst t ht, mul_zero]
        simp [heightDeriv, eq]
      have hrs := shiftedScale_zero (P := P) (κ := κ.phaseIndex) (t := t) (x := x) ht
        (f := fun u v => weightPoly 1 A.highOrder u * streamValue P A u v)
        (fun u hu => by rw [hst u hu, mul_zero])
      simp [reducedComps, ha, hder, hrs, hst t ht, hsw]
    · obtain ⟨hradial, hpolar⟩ := hD.typeOne_vanish κ hk ha
      obtain ⟨hrEdge, hpEdge⟩ := (hEdge κ hk).1 ha
      have hrad := zero A.radial (hD.field.radial_class κ hk ha).mesh hradial hrEdge
      have hpol := zero A.polar (hD.field.polar_class κ hk ha).mesh hpolar hpEdge
      have hder : heightDeriv (fun u v => polarFactor v *
          (weightPoly A.lowOrder A.highOrder u * axisFactor v * A.polar.evalHalf u v)) t x = 0 := by
        have eq : (fun v => polarFactor v * (weightPoly A.lowOrder A.highOrder t *
            axisFactor v * A.polar.evalHalf t v)) = fun _ => (0 : ℂ) :=
          funext fun v => by rw [hpol t ht, mul_zero, mul_zero]
        simp [heightDeriv, eq]
      have hrs := shiftedScale_zero (P := P) (κ := κ.phaseIndex) (t := t) (x := x) ht
        (f := fun u v => weightPoly A.lowOrder A.highOrder u * axisFactor v * A.radial.evalHalf u v)
        (fun u hu => by rw [hrad u hu, mul_zero])
      simp [reducedComps, ha, hder, hrs, hrad t ht, hpol t ht]
  ext i
  have hcomp : reducedComps P κ (D.amp κ) (chartCoord P y) (heightRatio y) = 0 := comps
  simp [keyVector, hcomp]

/-- The physical chart carries each checked compact edge to its support radius. -/
theorem actuator_zero_outside {D : CellLayerData k C nE nM} {F : GivenShapeEntry k} {H : ℝ}
    (h : ActuatorSupportFacts D F H) (hH : 0 ≤ H) (i : Fin k) (σ : ℝ) (y : Space) (hy : H < ‖y‖) :
    D.cert.actuator i σ y = 0 := by
  let P := F.actuatorParams i
  let e := F.actuatorEdge i
  have hL : 0 < P.chartLength := (h.actuatorParams_valid i).chartLength_pos
  have hden : 0 < ‖y‖ + P.chartLength := by positivity
  have he : e < 1 := (h.actuators_valid i).tb_lt
  have hedge : P.chartLength * e / (1-e) < ‖y‖ := (h.radius_le i).trans_lt hy
  have hchart : chartCoord P y ∈ Ioo e 1 := by
    refine ⟨(lt_div_iff₀ hden).mpr ?_, (div_lt_one hden).mpr (lt_add_of_pos_right _ hL)⟩
    have hr := (div_lt_iff₀ (sub_pos.mpr he)).mp hedge
    linarith only [hr, mul_sub ‖y‖ 1 e, mul_add e ‖y‖ P.chartLength,
      mul_comm ‖y‖ e, mul_comm P.chartLength e]
  have hpos : 0 < chartCoord P y := div_pos (hH.trans_lt hy) hden
  have ht : chartCoord P y ∈ Ioo (max 0 e) 1 := ⟨max_lt hpos hchart.1, hchart.2⟩
  rw [h.actuator_eq i]
  change shapeInfoField P (F.actuators i) σ y = 0
  unfold shapeInfoField complexField
  rw [Finset.sum_eq_zero (fun κ hk => keyVector_zero (h.actuators_valid i) (h.edge_break i) y ht σ κ hk),
    map_zero]

end

end AlpogeBuckmaster.Translation.ActuatorEnergy
