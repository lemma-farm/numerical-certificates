import Certificate.WeightEnclosureAdmissible
import Translation.WeightEnclosureBounds
import Translation.WeightEnclosureFrequency
import Translation.WeightEnclosureFlipGeometry
import Translation.WeightEnclosureNorms
import Translation.WeightEnclosureRatio
import Translation.WeightEnclosureSpeed

namespace AlpogeBuckmaster.Translation.WeightEnclosure
open NumericalCertificates RealNode ComplexNode Breakdown Breakdown.CertCell Breakdown.CellLayerSystem
noncomputable section

attribute [local irreducible] Region.Mem

def enclosureTests (seed : Tensor (Vec k)) (ε σ : ℝ) (y direction : Space)
    (ι : Label) : Tuple Tensor (EnclosureTests k) :=
  .cons (fun _ => ε) (.cons seed (.cons (fun _ => σ)
    (.cons (vector y) (.cons (vector direction)
      (.cons (fun o => if (o 0).val = 0 then ι.1 else ι.2) .nil)))))

def flattenGrad (v : Fin 3 × Fin 3 → ℂ) : Fin 9 → ℂ :=
  v ∘ (finProdFinEquiv : Fin 3 × Fin 3 ≃ Fin 9).symm

private theorem cnormSq_flattenGrad (v : Fin 3 × Fin 3 → ℂ) :
    cnormSq (flattenGrad v) = cnormSq v :=
  (finProdFinEquiv : Fin 3 × Fin 3 ≃ Fin 9).symm.sum_comp (fun i => ‖v i‖ ^ 2)

def complexSpace (v : Space) : Fin 3 → ℂ := fun i => (v i : ℂ)

private theorem norm_complexSpace (v : Space) : Real.sqrt (cnormSq (complexSpace v)) = ‖v‖ := by
  rw [EuclideanSpace.norm_eq]
  simp [cnormSq,complexSpace]

private theorem list_mem_pass (rs : List (Region P T)) (w : Tensor P) (xs : Tuple Tensor T)
    (pass : (rs.foldr Region.inter ⟨[],.ret .nil⟩).Mem w xs) : ∀ r ∈ rs, r.Mem w xs := by
  induction rs with
  | nil => simp
  | cons r tail ih =>
    have h := (Region.inter_mem _ _ _ _).mp pass
    intro b hb
    rcases List.mem_cons.mp hb with rfl|hb
    · exact h.1
    · exact ih h.2 b hb

private theorem enclosure_checked (s : Layout width c e m) (b : BoundLayout width e m)
    (p : EnclosurePrograms P k e m) (w : (enclosureCertificate s b p).witness)
    (seed : Tensor (Vec k)) (ε σ : ℝ) (y direction : Space) (ι : Label) (he : 0 < ε)
    (r : Region P (EnclosureTests k)) (mem : r ∈ enclosureChecks s b p) :
    r.Mem w.val (enclosureTests seed ε σ y direction ι) := by
  let tests := enclosureTests seed ε σ y direction ι
  have hp : (enclosureCertificate s b p).premise.Mem w.val tests := by
    unfold Region.Mem
    exact ⟨fun _ => he,trivial⟩
  exact list_mem_pass _ _ _ (w.property tests hp) r mem

private theorem harmonic_mem (s : Layout width c e m) (b : BoundLayout width e m)
    (p : EnclosurePrograms P k e m) (β : Label) (hβ : β ∈ b.labels)
    (r : Region P (EnclosureTests k)) (hr : r ∈ harmonicChecks p β) :
    r ∈ enclosureChecks s b p := by
  unfold BoundLayout.labels at hβ
  obtain ⟨h,hh,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hβ)
  unfold enclosureChecks
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨h,hh,hr⟩)))

private theorem eps_mem (s : Layout width c e m) (b : BoundLayout width e m)
    (p : EnclosurePrograms P k e m) (i : Fin e)
    (r : Region P (EnclosureTests k)) (hr : r ∈ epsChecks s p i) :
    r ∈ enclosureChecks s b p := by
  unfold enclosureChecks
  exact List.mem_append_left _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨i,List.mem_finRange i,hr⟩))

private theorem mu_mem (s : Layout width c e m) (b : BoundLayout width e m)
    (p : EnclosurePrograms P k e m) (i : Fin m)
    (r : Region P (EnclosureTests k)) (hr : r ∈ muChecks s p i) :
    r ∈ enclosureChecks s b p := by
  unfold enclosureChecks
  exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨i,List.mem_finRange i,hr⟩)

private theorem base_mem (s : Layout width c e m) (b : BoundLayout width e m)
    (p : EnclosurePrograms P k e m) (r : Region P (EnclosureTests k)) (hr : r ∈ baseChecks s p) :
    r ∈ enclosureChecks s b p := by
  unfold enclosureChecks
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hr))

/-- The gradient and convolution tests may use componentwise upper bounds. -/
def SumMajorizes (rows : Tuple Tensor [Vec n,R0,R0]) (actual : Fin n → ℝ)
    (bound ε : ℝ) : Prop :=
  ∃ upper : Fin n → ℝ, rows = sumArguments upper bound ε ∧ ∀ i, actual i ≤ upper i

/-- A first-derivative amplitude can be replayed directly or verified by
a separate numerical bound, for example a checked finite-secant limit. -/
def AmplitudeRead (rows : Tuple Tensor [CVec n,R0,R0]) (a : Fin n → ℂ)
    (bound ε : ℝ) : Prop :=
  rows = amplitudeArguments a bound ε ∨ Real.sqrt (cnormSq a) ≤ bound

/-- Identify the samples once, at the parameter selected by the common seed.
The certificate itself checks the inequalities between these samples. -/
structure EnclosureReads (p : EnclosurePrograms P k e m) (w : Tensor P)
    (weights : PieceWeights C e m) (period : ℝ) (h : HarmonicBounds) (W : ℝ → Space → Space)
    (HW : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (N : CoerciveNumbers)
    (seed : Tensor (Vec k)) (ε σ : ℝ) (y d : Space) (ι : Label) : Prop where
  ampW : ∀ β ∈ h.harmonics, (p.ampW β).eval (.cons w (enclosureTests seed ε σ y d ι)) =
    amplitudeArguments (modeVel β W σ y) (h.ampW β y) ε
  ampGradW : ∀ β ∈ h.harmonics, AmplitudeRead ((p.ampGradW β).eval (.cons w (enclosureTests seed ε σ y d ι)))
    (flattenGrad (modeGrad β (gradField W) σ y)) (h.ampGradW β y) ε
  ampVort : ∀ β ∈ h.harmonics, AmplitudeRead ((p.ampVort β).eval (.cons w (enclosureTests seed ε σ y d ι)))
    (curlOfGrad (modeGrad β (gradField W) σ y)) (h.ampVort β y) ε
  ampGradVort : ∀ β ∈ h.harmonics, (p.ampGradVort β).eval (.cons w (enclosureTests seed ε σ y d ι)) =
    amplitudeArguments (flattenGrad (curlGradOfSecondDeriv (modeSecondDeriv β HW σ y))) (h.ampGradVort β y) ε
  supVort : AmplitudeRead (p.supVort.eval (.cons w (enclosureTests seed ε σ y d ι)))
    (complexSpace (curlVec (fderiv ℝ (W σ) y))) (h.supVort y) ε
  supGradVort : p.supGradVort.eval (.cons w (enclosureTests seed ε σ y d ι)) =
    amplitudeArguments (complexSpace (CoerciveWeak.vortGradMap (HW σ y) d)) (h.supGradVort y*‖d‖) ε
  epsSpeed : ∀ β, (p.epsSpeed β).eval (.cons w (enclosureTests seed ε σ y d ι)) =
    speedArgs (W σ y) y (weights.epsP β).frame ((weights.epsP β).speed y) ε
  muSpeed : ∀ β, (p.muSpeed β).eval (.cons w (enclosureTests seed ε σ y d ι)) =
    speedArgs (W σ y) y (weights.muP β).frame ((weights.muP β).speed y) ε
  epsFrame : ∀ β, (p.epsFrame β).eval (.cons w (enclosureTests seed ε σ y d ι)) =
    .cons (fun _ => period) (.cons (fun _ => (weights.epsP β).frame) .nil)
  muFrame : ∀ β, (p.muFrame β).eval (.cons w (enclosureTests seed ε σ y d ι)) =
    .cons (fun _ => period) (.cons (fun _ => (weights.muP β).frame) .nil)
  muRatio : p.muRatio.eval (.cons w (enclosureTests seed ε σ y d ι)) =
    ratioArguments (fun j => (weights.muP j).wt y) (fun j => (weights.muP j).frame) period N.ratio ε
  epsSum : p.epsSum.eval (.cons w (enclosureTests seed ε σ y d ι)) =
    sumArguments (fun j => (weights.epsP j).wt y) N.epsSup ε
  epsGradSum : SumMajorizes (p.epsGradSum.eval (.cons w (enclosureTests seed ε σ y d ι)))
    (fun j => PieceWeights.wtGrad (weights.epsP j).wt y) N.epsGradSup ε
  conv : SumMajorizes (p.conv.eval (.cons w (enclosureTests seed ε σ y d ι)))
    ![weights.convD (weights.classOf ι) y,weights.shareHat h ι y] 1 ε

private theorem from_slack (a b : ℝ) (h : ∀ ε > 0, 0 < b-a+ε) : a ≤ b :=
  sub_nonneg.mp ((nonnegative_iff_positive_slack _).2 h)

def PresentsEnclosure (p : EnclosurePrograms P k e m) (w : Tensor P)
    (d : CellLayerData k C e m) (N : CoerciveNumbers) : Prop :=
  ∀ q ∈ d.cert.params, ∃ seed, ∀ ε σ y direction ι,
    EnclosureReads p w (d.pieces q) (d.cert.period q) (d.bounds q) d.given d.givenHess
      N seed ε σ y direction ι

def enclosureParameter (s : ShiftEnclosure.Layout) (w : Tensor (ShiftEnclosure.Data s))
    (seed : Tensor (Vec s.chart.parameters)) (i : Fin s.chart.parameters) : ℝ :=
  ((ShiftEnclosure.projectSeed s).eval (.cons w (.cons seed .nil))).get .here (vecCoord i)

/-- A single projected parameter represents every enclosure query on the
same seed. The parameter certificate covers the closed domain, including
degenerate box coordinates and a zero stiff radius. -/
theorem presentsEnclosure_of_shift (s : ShiftEnclosure.Layout) (v : (ShiftEnclosure.certificate s).witness)
    (p : EnclosurePrograms P s.chart.parameters e m) (w : Tensor P)
    (D : CellLayerData s.chart.parameters C e m) (N : CoerciveNumbers)
    (read : ∀ seed ε σ y direction ι,
      let q := enclosureParameter s v.val seed
      EnclosureReads p w (D.pieces q) (D.cert.period q) (D.bounds q) D.given D.givenHess
        N seed ε σ y direction ι) :
    PresentsEnclosure p w {D with cert := ShiftEnclosure.withParameters s v.val D.cert} N := by
  intro q hq
  have h : q ∈ Parameters.domain (ShiftEnclosure.adjoints s)
      (fun i => ShiftEnclosure.packedEntry v.val (ShiftEnclosure.offRadius s) i.val)
      (fun i => ShiftEnclosure.packedEntry v.val (ShiftEnclosure.offScale s) i.val)
      (ShiftEnclosure.packedEntry v.val 0 ScalarField.stiffRadius.column) := hq
  rw [← ShiftEnclosure.range_projectSeed s v] at h
  obtain ⟨z,hz⟩ := h
  let seed : Tensor (Vec s.chart.parameters) := fun u => z (u 0)
  refine ⟨seed,fun ε σ y dir i => ?_⟩
  have qeq : enclosureParameter s v.val seed = q := hz
  rw [← qeq]
  exact read seed ε σ y dir i

theorem enclosure_admissible (s : Layout width c e m) (b : BoundLayout width e m)
    (p : EnclosurePrograms P k e m) (w : (enclosureCertificate s b p).witness)
    (weights : Tensor (CVec width)) (D : CellLayerData k (Fin c) e m) (N : CoerciveNumbers)
    (ef : (Fin k → ℝ) → Fin e → ℝ) (mf : (Fin k → ℝ) → Fin m → ℝ)
    (read : PresentsEnclosure p w.val (withWeightBounds s b weights D ef mf) N) :
    let d := withWeightBounds s b weights D ef mf
    ∀ q ∈ d.cert.params, InstanceSplit.EnclosureAdmissibleClauses (d.pieces q) (d.cert.period q)
      (d.bounds q) d.given d.givenHess N.epsSup N.epsGradSup N.ratio := by
  intro d q hq
  obtain ⟨seed,samples⟩ := read q hq
  let h := d.bounds q
  let W := d.given
  let HW := d.givenHess
  let ws := d.pieces q
  let period := d.cert.period q
  have hlabels (β : Label) (hb : β ∈ h.harmonics) : β ∈ b.labels := hb
  have pass (r : Region P (EnclosureTests k)) (mem : r ∈ enclosureChecks s b p)
      (ε σ : ℝ) (y d : Space) (ι : Label) (he : 0 < ε) :=
    enclosure_checked s b p w seed ε σ y d ι he r mem
  have amplitude (n : ℕ) (f : TensorMap (P :: EnclosureTests k) [CVec n,R0,R0])
      (mem : amplitudeCheck n f ∈ enclosureChecks s b p) (a : Fin n → ℂ) (bound : ℝ)
      (σ : ℝ) (y direction : Space) (ι : Label)
      (present : ∀ ε, AmplitudeRead (f.eval (.cons w.val (enclosureTests seed ε σ y direction ι)))
        a bound ε) : Real.sqrt (cnormSq a) ≤ bound := by
    apply from_slack
    intro ε he
    rcases present ε with reads | checked
    · exact (amplitudeCheck_mem _ _ _ _ _ _ _ reads).1 (pass _ mem ε σ y direction ι he)
    · linarith
  have speed (f : TensorMap (P :: EnclosureTests k) [Vec 3,Vec 3,R0,R0,R0])
      (mem : speedCheck f ∈ enclosureChecks s b p) (a bound σ : ℝ) (y : Space)
      (present : ∀ ε, f.eval (.cons w.val (enclosureTests seed ε σ y 0 0)) =
        speedArgs (W σ y) y a bound ε) :
      ‖drift (W σ y) y a‖ ≤ bound := by
    apply from_slack
    intro ε he
    exact (speedCheck_mem _ _ _ _ _ _ _ _ (present ε)).1 (pass _ mem ε σ y 0 0 he)
  have sumBound (n : ℕ) (f : TensorMap (P :: EnclosureTests k) [Vec n,R0,R0])
      (mem : sumCheck n f ∈ enclosureChecks s b p) (a : Fin n → ℝ) (bound : ℝ) (y : Space) (ι : Label)
      (present : ∀ ε, SumMajorizes (f.eval (.cons w.val (enclosureTests seed ε 0 y 0 ι))) a bound ε) :
      (∑ j, a j) ≤ bound := by
    apply from_slack
    intro ε he
    obtain ⟨upper,reads,le⟩ := present ε
    have checked := (sumCheck_mem _ _ _ _ _ _ _ reads).1 (pass _ mem ε 0 y 0 ι he)
    have sums : (∑ i, a i) ≤ ∑ i, upper i := Finset.sum_le_sum (fun i _ => le i)
    linarith
  have ratioPass (ε : ℝ) (he : 0 < ε) (y : Space) :=
    (ratioChecks_mem (fun i => (s.mu i).modeList) _ _ _ _ _ _ _ _ he (samples ε 0 y 0 0).muRatio).1
      (pass _ (base_mem s b p _ (by simp [baseChecks])) ε 0 y 0 0 he)
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro β hb σ y
    exact amplitude 3 (p.ampW β) (harmonic_mem s b p β (hlabels β hb) _ (by simp [harmonicChecks]))
      _ _ σ y 0 0 (fun ε => Or.inl ((samples ε σ y 0 0).ampW β hb))
  · intro β hb σ y
    simpa only [cnormSq_flattenGrad] using amplitude 9 (p.ampGradW β)
      (harmonic_mem s b p β (hlabels β hb) _ (by simp [harmonicChecks]))
      _ _ σ y 0 0 (fun ε => (samples ε σ y 0 0).ampGradW β hb)
  · intro β hb σ y
    exact amplitude 3 (p.ampVort β) (harmonic_mem s b p β (hlabels β hb) _ (by simp [harmonicChecks]))
      _ _ σ y 0 0 (fun ε => (samples ε σ y 0 0).ampVort β hb)
  · intro β hb σ y
    simpa only [cnormSq_flattenGrad] using amplitude 9 (p.ampGradVort β)
      (harmonic_mem s b p β (hlabels β hb) _ (by simp [harmonicChecks]))
      _ _ σ y 0 0 (fun ε => Or.inl ((samples ε σ y 0 0).ampGradVort β hb))
  · intro σ φ y
    have axis : IsAxisymmetric h.supVort := chartBound_axisymmetric _ _
    change ‖curlVec (fderiv ℝ (W σ) (axialRot φ y))‖ ≤ h.supVort y
    rw [← axis φ y]
    simpa only [norm_complexSpace] using amplitude 3 p.supVort
      (base_mem s b p _ (by simp [baseChecks])) _ _ σ (axialRot φ y) 0 0
      (fun ε => (samples ε σ (axialRot φ y) 0 0).supVort)
  · intro σ φ y
    have axis : IsAxisymmetric h.supGradVort := chartBound_axisymmetric _ _
    let x := axialRot φ y
    let A := CoerciveWeak.vortGradMap (HW σ x)
    have point (v : Space) : ‖A v‖ ≤ h.supGradVort x*‖v‖ := by
      simpa only [norm_complexSpace] using amplitude 3 p.supGradVort
        (base_mem s b p _ (by simp [baseChecks])) _ _ σ x v 0 (fun ε => Or.inl ((samples ε σ x v 0).supGradVort))
    have bv : 0 ≤ h.supGradVort x := by
      have hx : ‖unitVector 0‖ = 1 := by simp [unitVector]
      simpa only [hx,mul_one] using (norm_nonneg (A (unitVector 0))).trans (point (unitVector 0))
    exact (ContinuousLinearMap.opNorm_le_bound A bv point).trans_eq (axis φ y)
  · intro β σ φ y
    have axis : IsAxisymmetric (ws.epsP β).speed := chartBound_axisymmetric _ _
    exact speed_with_rotation W (ws.epsP β).speed (ws.epsP β).frame axis
      (fun σ x => speed (p.epsSpeed β) (eps_mem s b p β _ (by simp [epsChecks]))
        _ _ σ x (fun ε => (samples ε σ x 0 0).epsSpeed β)) σ φ y
  · intro β σ φ y
    have axis : IsAxisymmetric (ws.muP β).speed := chartBound_axisymmetric _ _
    exact speed_with_rotation W (ws.muP β).speed (ws.muP β).frame axis
      (fun σ x => speed (p.muSpeed β) (mu_mem s b p β _ (by simp [muChecks]))
        _ _ σ x (fun ε => (samples ε σ x 0 0).muSpeed β)) σ φ y
  · intro β
    exact (oneSidedCheck_mem _ _ _ _ _ _ ((samples 1 0 0 0 0).epsFrame β)).1
      (pass _ (eps_mem s b p β _ (by simp [epsChecks])) 1 0 0 0 0 zero_lt_one)
  · intro β
    exact (oneSidedCheck_mem _ _ _ _ _ _ ((samples 1 0 0 0 0).muFrame β)).1
      (pass _ (mu_mem s b p β _ (by simp [muChecks])) 1 0 0 0 0 zero_lt_one)
  · intro y ι
    exact from_slack _ _ (fun ε he => (ratioPass ε he y).2 ι)
  · exact (nonnegative_iff_positive_slack _).2 (fun ε he => (ratioPass ε he 0).1)
  · intro y
    exact sumBound e p.epsSum (base_mem s b p _ (by simp [baseChecks]))
      _ _ y 0 (fun ε => ⟨_,(samples ε 0 y 0 0).epsSum,fun _ => le_rfl⟩)
  · intro y
    exact sumBound e p.epsGradSum (base_mem s b p _ (by simp [baseChecks]))
      _ _ y 0 (fun ε => (samples ε 0 y 0 0).epsGradSum)
  · intro ι y
    have bound := sumBound 2 p.conv (base_mem s b p _ (by simp [baseChecks]))
      _ _ y ι (fun ε => (samples ε 0 y 0 ι).conv)
    simp only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one] at bound
    linarith

end
end AlpogeBuckmaster.Translation.WeightEnclosure
