import Translation.InstanceDataModelEvalPoly
import Translation.InstanceDataModelEvalPoint
import Translation.AppendBlock

namespace AlpogeBuckmaster.Translation.InstanceModel
open NumericalCertificates RealNode ComplexNode CellPolynomials Breakdown.CertCell
open Breakdown.CellCert.CellAnalysis (CellBox)
open private mixWave addWave from Certificate.InstanceDataModelEval
open private one from Translation.AppendBlock
noncomputable section

private def delta (i j : ℤ) : ℝ := ((if i-j=0 then 1 else 0 : ℤ) : ℝ)

private theorem delta_fin (i j : Fin n) : delta i.val j.val = if i=j then 1 else 0 := by
  by_cases h : i=j <;> simp [delta,sub_eq_zero,h,Fin.ext_iff.symm]

private theorem sum_scalar {A : Type*} [AddCommMonoid A] (a : A) : (∑ _ : Coord [], a) = a := by
  simp [Coord]

private def sign (j : ℤ) : ℝ := 2*delta j 0-1

private theorem sign_value (j : ℤ) : sign j = if j=0 then 1 else -1 := by
  by_cases h : j=0 <;> norm_num [sign,delta,h]

def modeSign (f : Field) (j : ℤ) : ℝ :=
  match f with
  | .velocity | .vorticity => sign j
  | .strain | .vorticityGrad => sign (j/3)*sign (j%3)

def waveAt (s : Layout n) (w : Tensor (Data s)) (K : Fin n) (f : Field) (m : ℕ)
    (B : CellBox) (r z up σ θ : ℝ) (ι : Label) (a : ℕ) : ℝ :=
  (labelPhase m ι σ θ * ((up : ℂ)*(polynomial s w K f ι a).eval B (r,z) +
    ((1-up)*modeSign f a : ℝ) • (polynomial s w K f (reflectLabel ι) a).eval B (r,z))).re

private theorem mixWave_eval (f : Field)
    (ap an : Tensor (CVec f.components)) (phase : ℂ) (up : ℝ) (a : Fin f.components) :
    ((mixWave f).eval (.cons ap (.cons an (.cons (fun _ => phase) (.cons (fun _ => up) .nil))))).get
      .here (vecCoord a) =
      (phase*((up : ℂ)*ap (vecCoord a) + (↑((1-up)*modeSign f a.val) : ℂ)*an (vecCoord a))).re := by
  have expanded :
      ((mixWave f).eval (.cons ap (.cons an (.cons (fun _ => phase) (.cons (fun _ => up) .nil))))).get
        .here (vecCoord a) =
        ∑ p : Coord [f.components], ∑ q : Coord [f.components], ∑ _ : Coord [], ∑ _ : Coord [],
          (phase*((up : ℂ)*ap p + (↑((1-up)*modeSign f a.val) : ℂ)*an q)).re *
            delta a.val (p 0).val * delta a.val (q 0).val := by
    cases f <;> rfl
  rw [expanded]
  simp only [sum_scalar,sumVector]
  change (∑ p : Fin f.components, ∑ q : Fin f.components,
    (phase*((up : ℂ)*ap (vecCoord p) + (↑((1-up)*modeSign f a.val) : ℂ)*an (vecCoord q))).re *
      delta a.val p.val * delta a.val q.val) = _
  simp [delta_fin,mul_ite]

/-- Evaluate a signed phase and both polynomial traces at one physical point,
then select the correct trace and reflected component signs. -/
theorem waveValue_eval (s : Layout n) (K : Fin n) (f : Field) (m : ℕ) (ι : Label)
    (w : Tensor (Data s)) (B : CellBox) (r z up σ θ : ℝ) (a : Fin f.components) :
    ((waveValue s K f m ι).eval (evalArgs s w B r z up (Complex.exp ((θ : ℂ)*Complex.I)) σ)).get
      .here (vecCoord a) = waveAt s w K f m B r z up σ θ ι a.val := by
  let unit := Complex.exp ((θ : ℂ)*Complex.I)
  let input := evalArgs s w B r z up unit σ
  let pos := ((localPoly s K f ι).eval input).get .here
  let neg := ((localPoly s K f (reflectLabel ι)).eval input).get .here
  have ep : (localPoly s K f ι).eval input = .cons pos .nil := one _
  have en : (localPoly s K f (reflectLabel ι)).eval input = .cons neg .nil := one _
  change ((waveValue s K f m ι).eval input).get .here (vecCoord a) = _
  unfold waveValue
  rw [TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval, TensorMap.pairMaps_eval, TensorMap.pairMaps_eval,
    TensorMap.pipeMaps_eval]
  simp only [ep,en]
  change ((mixWave f).eval (.cons pos (.cons neg
    (((phaseValue m ι).eval (.cons (fun _ => unit) (.cons (fun _ => σ) .nil))).append
      (.cons (fun _ => up) .nil))))).get .here (vecCoord a) = _
  rw [phaseValue_eval m ι σ θ]
  change ((mixWave f).eval (.cons pos (.cons neg
    (.cons (fun _ => labelPhase m ι σ θ) (.cons (fun _ => up) .nil))))).get .here (vecCoord a) = _
  rw [mixWave_eval]
  have hp : pos (vecCoord a) = (polynomial s w K f ι a.val).eval B (r,z) :=
    localPoly_eval s K f ι w B r z up unit σ a
  have hn : neg (vecCoord a) = (polynomial s w K f (reflectLabel ι) a.val).eval B (r,z) :=
    localPoly_eval s K f (reflectLabel ι) w B r z up unit σ a
  rw [hp,hn]
  simp [waveAt,Complex.real_smul]

private theorem addWave_eval (l r : Tensor (Vec c)) (a : Fin c) :
    ((addWave c).eval (.cons l (.cons r .nil))).get .here (vecCoord a) = l (vecCoord a)+r (vecCoord a) := by
  change (∑ u : Coord [c], ∑ v : Coord [c],
    (l u+r v)*delta a.val (u 0).val*delta a.val (v 0).val) = _
  simp only [sumVector]
  change (∑ u : Fin c, ∑ v : Fin c,
    (l (vecCoord u)+r (vecCoord v))*delta a.val u.val*delta a.val v.val) = _
  simp [delta_fin,mul_ite]

/-- Sum all static labels in a cell, with each reflection evaluated before
its azimuthal and temporal phase is applied. -/
theorem sumWaves_eval (s : Layout n) (K : Fin n) (f : Field) (m : ℕ) (keys : List Label)
    (w : Tensor (Data s)) (B : CellBox) (r z up σ θ : ℝ) (a : Fin f.components) :
    ((sumWaves s K f m keys).eval (evalArgs s w B r z up (Complex.exp ((θ : ℂ)*Complex.I)) σ)).get
      .here (vecCoord a) = (keys.map (fun ι => waveAt s w K f m B r z up σ θ ι a.val)).sum := by
  induction keys with
  | nil => rfl
  | cons ι rest ih =>
    rw [sumWaves,TensorMap.pipeMaps_eval,TensorMap.pairMaps_eval,
      one ((waveValue s K f m ι).eval _),one ((sumWaves s K f m rest).eval _)]
    change ((addWave f.components).eval (.cons (((waveValue s K f m ι).eval _).get .here)
      (.cons (((sumWaves s K f m rest).eval _).get .here) .nil))).get .here (vecCoord a) = _
    rw [addWave_eval,waveValue_eval,ih]
    rfl

/-- Converting the deduplicated static labels to the decoder's finite set
preserves the value of the harmonic sum. -/
theorem fieldWaves_eval (s : Layout n) (K : Fin n) (f : Field) (m : ℕ)
    (w : Tensor (Data s)) (B : CellBox) (r z up σ θ : ℝ) (a : Fin f.components) :
    ((sumWaves s K f m (evaluationLabels s K f)).eval
      (evalArgs s w B r z up (Complex.exp ((θ : ℂ)*Complex.I)) σ)).get .here (vecCoord a) =
      ∑ ι ∈ labels s K f, waveAt s w K f m B r z up σ θ ι a.val := by
  rw [sumWaves_eval, ← evaluationLabels_toFinset]
  exact (List.sum_toFinset _ (List.nodup_dedup _)).symm

private theorem component_zero (a : Fin 3) : (a.val : ℤ) = 0 ↔ a = 0 := by
  rw [Int.natCast_eq_zero, Fin.val_eq_zero_iff]

theorem vector_sign (a : Fin 3) :
    modeSign .velocity a.val = frameSign a ∧ modeSign .vorticity a.val = frameSign a := by
  simp only [modeSign,sign_value,component_zero,frameSign,and_self]

theorem matrix_sign (a b : Fin 3) :
    modeSign .strain (3*a.val+b.val : ℕ) = frameSign a*frameSign b ∧
      modeSign .vorticityGrad (3*a.val+b.val : ℕ) = frameSign a*frameSign b := by
  have a' : ((3*a.val+b.val : ℕ) : ℤ)/3 = a.val := by
    have h := b.isLt
    push_cast
    omega
  have b' : ((3*a.val+b.val : ℕ) : ℤ)%3 = b.val := by
    have h := b.isLt
    push_cast
    omega
  simp only [modeSign,a',b',sign_value,component_zero,frameSign,and_self]

end
end AlpogeBuckmaster.Translation.InstanceModel
