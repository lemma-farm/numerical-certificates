import Auxiliary.TreeGaugeKernel
import Translation.WeightEnclosureNorms
import Translation.AssemblyRowFunctionals
import Translation.CellPolynomials
import Translation.InstanceDataModelEvalPoint

namespace AlpogeBuckmaster.Translation.AssemblyRows
open Breakdown Breakdown.CertCell Assembly Breakdown.CellCert.CellAnalysis
open NumericalCertificates RealNode ComplexNode
noncomputable section

variable {D : CellLayerData k C e m} {R : CellCalculus.CellCalculusEntry D}

private def scalarCoord : Coord [] := fun j => j.elim0

private def groupPhase (m : ℕ) (ι : ℤ × ℤ) (σ θ : ℝ) : ℂ :=
  ((InstanceModel.phaseValue m ι).eval
    (.cons (fun _ => Complex.exp ((θ : ℂ) * Complex.I)) (.cons (fun _ => σ) .nil))).get .here scalarCoord

private theorem groupPhase_eq (m : ℕ) (ι : ℤ × ℤ) (σ θ : ℝ) :
    groupPhase m ι σ θ = labelPhase m ι σ θ := by
  unfold groupPhase
  rw [InstanceModel.phaseValue_eval]
  rfl

/-- A group amplitude is the product of its Fourier row with the table of its three components. -/
def groupValue (labels : Finset (ℤ × ℤ)) (f : (ℤ × ℤ) → Fin 3 → ℂ)
    (m : ℕ) (σ θ : ℝ) (j : Fin 3) : ℂ :=
  let index := Fintype.equivFin labels
  let phase : Tensor (CMat 1 (Fintype.card labels)) :=
    fun o => groupPhase m (index.symm (o 1)).val σ θ
  let components : Tensor (CMat (Fintype.card labels) 3) :=
    fun o => f (index.symm (o 0)).val (o 1)
  TreeGauge.productValue phase components (pairCoord 0 j)

theorem groupValue_eq (labels : Finset (ℤ × ℤ)) (f : (ℤ × ℤ) → Fin 3 → ℂ)
    (m : ℕ) (σ θ : ℝ) (j : Fin 3) :
    groupValue labels f m σ θ j = ∑ α ∈ labels, labelPhase m α σ θ * f α j := by
  unfold groupValue
  rw [TreeGauge.productValue_at]
  simp only [groupPhase_eq]
  let g (α : ℤ × ℤ) := labelPhase m α σ θ * f α j
  change (∑ i : Fin (Fintype.card labels), g ((Fintype.equivFin labels).symm i).val) = _
  exact ((Fintype.equivFin labels).symm.sum_comp (fun a : labels => g a.val)).trans
    (Finset.sum_attach labels g)

private def groupPoly (curl : Bool) (D : CellLayerData k C e m) (K : Fin D.mesh.count)
    (ι : ℤ × ℤ) (j : Fin 3) : CellPoly :=
  (if curl then D.model.vorticity else D.model.velocity).comp K ι j

/-- On the closed cell the group table uses the original model coefficients. -/
def groupComponent (curl : Bool) (D : CellLayerData k C e m) (K : Fin D.mesh.count)
    (p : ℝ × ℝ) (ι : ℤ × ℤ) (j : Fin 3) : ℂ :=
  let P := groupPoly curl D K ι j
  let box := D.mesh.box K
  ((CellPolynomials.evaluate P.deg).eval
    (.cons (fun o => P.coef (o 0) (o 1))
      (.cons (fun _ => box.r₁) (.cons (fun _ => box.r₂) (.cons (fun _ => box.z₁)
      (.cons (fun _ => box.z₂) (.cons (fun _ => p.1) (.cons (fun _ => p.2) .nil)))))))).get .here scalarCoord

private theorem groupComponent_eq (curl : Bool) (D : CellLayerData k C e m)
    (K : Fin D.mesh.count) (p : ℝ × ℝ) (ι : ℤ × ℤ) (j : Fin 3) :
    groupComponent curl D K p ι j = (groupPoly curl D K ι j).eval (D.mesh.box K) p := by
  let P := groupPoly curl D K ι j
  let a : Tensor (CMat (P.deg+1) (P.deg+1)) := fun o => P.coef (o 0) (o 1)
  have h : CellPolynomials.decodeCellPoly P.deg a = P := by
    unfold a P
    generalize groupPoly curl D K ι j = Q
    cases Q
    rfl
  exact (CellPolynomials.evaluate_cellPoly P.deg a (D.mesh.box K) p scalarCoord).trans
    (congrArg (fun Q => Q.eval (D.mesh.box K) p) h)

def groupCap (curl : Bool) (P : CouplingEntries D R) (K : Fin D.mesh.count)
    (g : Fin (P.potential K).groupCount) : ℝ :=
  if curl then (P.potential K).groupCurl g else (P.potential K).groupVel g

/-- The two amplitudes are tested on the harmonic lists and caps of the same coupling entry. -/
def GroupAmplitudeChecks (P : CouplingEntries D R) : Prop :=
  ∀ K g (curl : Bool), ∀ p ∈ (D.mesh.box K).rect, ∀ σ θ ε : ℝ, 0 < ε →
    allPositive [[]] ((WeightEnclosure.amplitudeRows 3).eval
      (WeightEnclosure.amplitudeArguments
        (groupValue ((P.potential K).groupHarmonics g) (groupComponent curl D K p)
          D.azimuthOrder σ θ) |groupCap curl P K g| ε))

set_option maxHeartbeats 700000 in
theorem GroupAmplitudeChecks.bound {P : CouplingEntries D R} (h : GroupAmplitudeChecks P)
    (mesh : IsCellMesh D.mesh) (K : Fin D.mesh.count) (g : Fin (P.potential K).groupCount)
    (curl : Bool) (p : ℝ × ℝ) (hp : p ∈ (D.mesh.box K).rect) (σ θ : ℝ) :
    cnormSq (fun j => ∑ α ∈ (P.potential K).groupHarmonics g, labelPhase D.azimuthOrder α σ θ *
      (if curl then modelVorticity D K α p j else modelVelocity D K α p j)) ≤ groupCap curl P K g ^ 2 := by
  let v := groupValue ((P.potential K).groupHarmonics g) (groupComponent curl D K p)
    D.azimuthOrder σ θ
  have a : Real.sqrt (cnormSq v) ≤ |groupCap curl P K g| := by
    apply sub_nonneg.mp
    apply (nonnegative_iff_positive_slack _).2
    intro ε hε
    have hp := h K g curl p hp σ θ ε hε
    rw [WeightEnclosure.amplitudeRows_eval] at hp
    exact hp.1 (fun i => i.elim0)
  have sq := pow_le_pow_left₀ (Real.sqrt_nonneg _) a 2
  have nn : 0 ≤ cnormSq v := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [Real.sq_sqrt nn, sq_abs] at sq
  have hz : 0 ≤ p.2 := (mesh.box_valid K).z_order.1.trans hp.2.1
  have entry (ι : ℤ × ℤ) (j : Fin 3) :
      groupComponent curl D K p ι j =
        if curl then modelVorticity D K ι p j else modelVelocity D K ι p j := by
    rw [groupComponent_eq]
    cases curl <;> simp [groupPoly, modelVorticity, modelVelocity, CellVecField.planeValue, labelValueAt, hz]
  have veq : v = fun j => ∑ α ∈ (P.potential K).groupHarmonics g, labelPhase D.azimuthOrder α σ θ *
      (if curl then modelVorticity D K α p j else modelVelocity D K α p j) := by
    funext j
    unfold v
    rw [groupValue_eq]
    simp_rw [entry]
  rwa [veq] at sq

theorem GroupAmplitudeChecks.velocity {P : CouplingEntries D R} (h : GroupAmplitudeChecks P)
    (mesh : IsCellMesh D.mesh) :
    ∀ K g, ∀ p ∈ (D.mesh.box K).rect, ∀ σ θ : ℝ,
      cnormSq (fun a => ∑ α ∈ (P.potential K).groupHarmonics g,
        labelPhase D.azimuthOrder α σ θ * modelVelocity D K α p a) ≤ (P.potential K).groupVel g ^ 2 :=
  fun K g p hp σ θ => by simpa only [Bool.false_eq_true, ite_false, groupCap] using h.bound mesh K g false p hp σ θ

theorem GroupAmplitudeChecks.curl {P : CouplingEntries D R} (h : GroupAmplitudeChecks P)
    (mesh : IsCellMesh D.mesh) :
    ∀ K g, ∀ p ∈ (D.mesh.box K).rect, ∀ σ θ : ℝ,
      cnormSq (fun a => ∑ α ∈ (P.potential K).groupHarmonics g,
        labelPhase D.azimuthOrder α σ θ * modelVorticity D K α p a) ≤ (P.potential K).groupCurl g ^ 2 :=
  fun K g p hp σ θ => by simpa only [ite_true, groupCap] using h.bound mesh K g true p hp σ θ

end
end AlpogeBuckmaster.Translation.AssemblyRows
