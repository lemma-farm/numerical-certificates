import Certificate.InstanceDataReductionSecantCertificate
import Translation.InstanceDataReductionSecants
import Translation.ReferenceSecantEnvelope
import Translation.WeightEnclosureReduction

namespace AlpogeBuckmaster.Translation.WeightEnclosure.Cumulative

open NumericalCertificates RealNode ComplexNode Breakdown Breakdown.CertCell Breakdown.CellLayerSystem
open Breakdown.CertCell.GivenShape Breakdown.CoerciveWeak FourierReference InstanceData
open private secantPremise secantQuery secantWeights gradientRow modalCurlRow physicalCurlRow modalRows secantRows
  headSlots tailSlots enclosureHead secantTail from Certificate.InstanceDataReductionSecantCertificate
open private list_mem_pass from Translation.WeightEnclosureAdmissible
open private baseArgs_eval from Translation.WeightEnclosureReduction
open private pull_mem select_all select_lift from Translation.AppendBlock
open private dataMap from Certificate.AppendBlock
open private withInputs inputRefs liftRefs withBound withVars scalarSlot from NumericalCertificates.DSL
open private sumPositions lookup from NumericalCertificates.Real
open private root_premise from Translation.InstanceDataReduction
noncomputable section

set_option maxHeartbeats 1200000

abbrev radius (k : SecantLayout) : ℝ := 1 / (1 + (k.radiusDenominator : ℝ))

private theorem radius_pos (k : SecantLayout) : 0 < radius k := by positivity

abbrev secantTests (ε σ : ℝ) (y : Space) (h : ℝ) : Tuple Tensor SecantTests :=
  .cons (fun _ => ε) (.cons (fun _ => σ) (.cons (vector y) (.cons (fun _ => h) .nil)))

private theorem secant_admitted (s : Reduction.Layout n width c e m) (k : SecantLayout)
    (w : Tensor (Reduction.Data s)) (ε σ : ℝ) (y : Space) (h : ℝ) (he : 0 < ε) (hh : h ∈ Set.Ioo 0 (radius k)) :
    (secantCertificate s k).premise.Mem w (secantTests ε σ y h) := by
  simp only [secantCertificate, secantPremise, Region.Mem, secantTests, withInputs, inputRefs, liftRefs,
    withBound, withVars, scalarSlot, TensorMap.eval, Step.eval, selectTensors, sumPositions,
    Tuple.get, allPositive]
  refine ⟨fun _ => he, fun _ => hh.1, fun _ => ?_, trivial⟩
  dsimp only [HAdd.hAdd, Add.add, HSub.hSub, Sub.sub, HDiv.hDiv, Div.div, OfNat.ofNat, Expr.eval, lookup, Tuple.get]
  simp [Coord, Tuple.get]
  change (0 : ℝ) < radius k - h
  exact sub_pos.mpr hh.2

private theorem selectHead (a : Tuple Tensor T) (b : Tuple Tensor S) :
    selectTensors (a.append b) (headSlots S T) = a := by
  induction a with
  | nil => rfl
  | cons x a ih =>
    change Tuple.cons x (selectTensors (.cons x (a.append b)) (liftRefs _ (headSlots S _))) = _
    rw [select_lift, ih]

private theorem selectTail (a : Tuple Tensor T) (b : Tuple Tensor S) :
    selectTensors (a.append b) (tailSlots S T) = b := by
  induction a with
  | nil => exact select_all b
  | cons x a ih =>
    change selectTensors (.cons x (a.append b)) (liftRefs _ (tailSlots S _)) = _
    rw [select_lift, ih]

private theorem projections (s : Reduction.Layout n width c e m) (w : Tensor (Reduction.Data s))
    (a : Tuple Tensor (Tests s)) (b : Tuple Tensor SecantTests) :
    (enclosureHead s).eval (.cons w (a.append b)) = .cons w a ∧
    (secantTail s).eval (.cons w (a.append b)) = .cons w b := by
  change Tuple.cons w (selectTensors (.cons w (a.append b)) (liftRefs _ (headSlots SecantTests (Tests s)))) = .cons w a ∧
    Tuple.cons w (selectTensors (.cons w (a.append b)) (liftRefs _ (tailSlots SecantTests (Tests s)))) = .cons w b
  rw [select_lift, select_lift, selectHead, selectTail]
  exact ⟨rfl,rfl⟩

attribute [local irreducible] Region.Mem

/-- Project the ordinary enclosure witness without changing the candidate. -/
def enclosureWitnessOfSecants (s : Reduction.Layout n width c e m)
    (p : EnclosurePrograms (Reduction.Data s) (Parameters s) e m) (reps : Finset Label) (k : SecantLayout)
    (w : (withSecantCertificate s p reps k).witness) : (certificate s p reps).witness := by
  refine ⟨w.val, fun xs hp => ?_⟩
  let δ := radius k / 2
  have r := radius_pos k
  let ys := secantTests 1 0 0 δ
  have query := projections s w.val xs ys
  have sec : (secantCertificate s k).premise.Mem w.val ys :=
    secant_admitted s k w.val 1 0 0 δ zero_lt_one (by change 0 < δ ∧ δ < radius k; constructor <;> dsimp [δ] <;> linarith)
  have prem : (withSecantCertificate s p reps k).premise.Mem w.val (xs.append ys) := by
    simp only [withSecantCertificate, Region.inter_mem]
    exact ⟨(pull_mem _ _ _ _ _ _ query.1).2 hp, (pull_mem _ _ _ _ _ _ query.2).2 sec⟩
  have pass := w.property _ prem
  simp only [withSecantCertificate, Region.inter_mem] at pass
  exact (pull_mem _ _ _ _ _ _ query.1).1 pass.1

/-- Project the additional finite rows on the same candidate and default the
original enclosure query to an accepted positive slack. -/
def secantWitness (s : Reduction.Layout n width c e m)
    (p : EnclosurePrograms (Reduction.Data s) (Parameters s) e m) (reps : Finset Label) (k : SecantLayout)
    (w : (withSecantCertificate s p reps k).witness) : (secantCertificate s k).witness := by
  refine ⟨w.val, fun ys hs => ?_⟩
  let baseTests : Tuple Tensor (Reduction.Tests s) :=
    .cons (fun _ => 1) (.cons (fun _ => 0) (.cons (fun _ => 0) (.cons (fun _ => 0)
      (.cons (fun _ => 0) (.cons (fun _ => 0) (.cons (fun _ => 0) (.cons (fun _ => 0) .nil)))))))
  let tail : Tuple Tensor [Vec 3,Flags 2] := .cons (fun _ => 0) (.cons (fun _ => 0) .nil)
  let xs : Tuple Tensor (Tests s) := baseTests.append tail
  have base : (Reduction.certificate s).premise.Mem w.val baseTests :=
    root_premise s w.val baseTests (fun _ => zero_lt_one)
  have hp : (certificate s p reps).premise.Mem w.val xs :=
    (pull_mem _ _ _ _ _ _ (baseArgs_eval s w.val baseTests tail)).2 base
  have query := projections s w.val xs ys
  have prem : (withSecantCertificate s p reps k).premise.Mem w.val (xs.append ys) := by
    simp only [withSecantCertificate, Region.inter_mem]
    exact ⟨(pull_mem _ _ _ _ _ _ query.1).2 hp, (pull_mem _ _ _ _ _ _ query.2).2 hs⟩
  have pass := w.property _ prem
  simp only [withSecantCertificate, Region.inter_mem] at pass
  exact (pull_mem _ _ _ _ _ _ query.2).1 pass.2

private theorem checked_row (s : Reduction.Layout n width c e m) (k : SecantLayout)
    (w : (secantCertificate s k).witness) (r : Region (Reduction.Data s) SecantTests) (hr : r ∈ secantRows s k)
    (ε σ : ℝ) (y : Space) (h : ℝ) (he : 0 < ε) (hh : h ∈ Set.Ioo 0 (radius k)) :
    r.Mem w.val (secantTests ε σ y h) :=
  list_mem_pass _ _ _ (w.property _ (secant_admitted s k w.val ε σ y h he hh)) r hr

private theorem envelopeRow (s : Reduction.Layout n width c e m) (k : SecantLayout)
    (w : (secantCertificate s k).witness) (m : TensorMap [Reduction.Data s,R0,Vec 3,R0] [CVec l])
    (b : ChartBoundLayout width) (curvature : ℕ) (σ : ℝ) (y : Space)
    (mem : secantEnvelopeCheck m s.weights.weights.length b (secantQuery s curvature) (secantWeights s) ∈ secantRows s k) :
    SecantChecks m w.val σ y (radius k)
      ((decodeChartBound b (Reduction.weightData s w.val)).eval
        (decodeWeights s.weights.weights (Reduction.weightData s w.val)).chart y) (curvature : ℝ) := by
  let tests (h ε : ℝ) := secantTests ε σ y h
  apply secantChecks_of_envelope m s.weights.weights.length b (secantQuery s curvature) (secantWeights s)
    w.val w.val (Reduction.weightData s w.val) _ rfl σ y (radius k) (curvature : ℝ) tests
  · intro h ε
    rfl
  · intro h ε
    unfold secantWeights dataMap
    rw [TensorMap.pipeMaps_eval]
    exact weightInput_eval s w.val
  · intro h hh ε he
    exact checked_row s k w _ mem ε σ y h he hh

private theorem findHarmonic (s : Reduction.Layout n width c e m) (β : Label) (hβ : β ∈ s.weights.bounds.labels) :
    ∃ b, s.weights.bounds.harmonics.find? (fun b => b.label == β) = some b ∧ b.label = β := by
  cases eq : s.weights.bounds.harmonics.find? (fun b => b.label == β) with
  | some b => exact ⟨b,rfl,by simpa using List.find?_some eq⟩
  | none =>
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hβ)
    have h := (List.find?_eq_none.mp eq) b hb
    simp at h

private theorem modal_row_mem (s : Reduction.Layout n width c e m) (k : SecantLayout) (β : Label)
    (hβ : β ∈ s.weights.bounds.labels) (r : Region (Reduction.Data s) SecantTests) (h : r ∈ modalRows s k β) :
    r ∈ secantRows s k :=
  List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨β,List.mem_dedup.mpr (List.mem_toFinset.mp hβ),h⟩)

/-- All three first-derivative inequalities on the cumulative paper data. -/
structure SecantBounds (d : CellLayerData k C e m) : Prop where
  ampGradW : ∀ q, ∀ β ∈ (d.bounds q).harmonics, ∀ σ y,
    Coercive.gradAmp (gradField d.given) β σ y ≤ (d.bounds q).ampGradW β y
  ampVort : ∀ q, ∀ β ∈ (d.bounds q).harmonics, ∀ σ y,
    Coercive.vortAmp (gradField d.given) β σ y ≤ (d.bounds q).ampVort β y
  supVort : ∀ q σ y, ‖curlVec (fderiv ℝ (d.given σ) y)‖ ≤ (d.bounds q).supVort y

/-- Each bound follows from the matching finite stencil rows of the combined
witness, with the spatial derivative supplied by the regular decoded keys. -/
theorem secantBounds_of_witness
    (modes : ∀ (c : ProfileField.Chart) (rs : List ProfileField.Member)
      (v : (ProfileField.certificate c rs).witness),
        ExactModes (ProfileField.shapeParams c rs v.val) (ProfileField.givenJets c rs v.val).model)
    (regular : ∀ (c : ProfileField.Chart) (rs : List ProfileField.Member)
      (v : (ProfileField.certificate c rs).witness),
        DifferentiableKeys (ProfileField.shapeParams c rs v.val) (ProfileField.givenJets c rs v.val).model)
    (agree : ∀ (c : ProfileField.Chart) (rs : List ProfileField.Member)
      (v : (ProfileField.certificate c rs).witness), ProfileField.AgreesWithPaper c rs v.val)
    (velocity : ∀ (c : ProfileField.Chart) (rs : List ProfileField.Member)
      (v : (ProfileField.certificate c rs).witness),
        let P := ProfileField.shapeParams c rs v.val
        let J := (ProfileField.givenJets c rs v.val).model
        VelocityFormula P J ∧ ConjugateKeys P J ∧ FlipKeys P J)
    (s : Reduction.Layout n width c e m) (p : EnclosurePrograms (Reduction.Data s) (Parameters s) e m)
    (reps : Finset Label) (k : SecantLayout) (w : (withSecantCertificate s p reps k).witness)
    (D : CellLayerData (Parameters s) (Fin c) e m) (count : D.mesh.count = n) (B : ReductionEntries (Parameters s)) :
    SecantBounds (Reduction.decodedData s w.val reps D count B) := by
  let d := Reduction.decodedData s w.val reps D count B
  let ce := enclosureWitnessOfSecants s p reps k w
  let cw := secantWitness s p reps k w
  let raw := Reduction.weightData s w.val
  let A := (decodeWeights s.weights.weights raw).chart
  have labels (q : Fin (Parameters s) → ℝ) : (d.bounds q).harmonics = s.weights.bounds.labels :=
    (harmonicCatalog_eq s w.val reps D count B q).trans (harmonicCatalog_checked s p ce).symm
  have all (q : Fin (Parameters s) → ℝ) (β : Label) (hβ : β ∈ (d.bounds q).harmonics) (σ : ℝ) (y : Space) :
      Coercive.gradAmp (gradField d.given) β σ y ≤ (d.bounds q).ampGradW β y ∧
      Coercive.vortAmp (gradField d.given) β σ y ≤ (d.bounds q).ampVort β y ∧
      ‖curlVec (fderiv ℝ (d.given σ) y)‖ ≤ (d.bounds q).supVort y := by
    have hβ' := labels q ▸ hβ
    obtain ⟨b, found, label⟩ := findHarmonic s β hβ'
    have gm : gradientRow s k b ∈ secantRows s k :=
      modal_row_mem s k β hβ' _ (by simp [modalRows,found])
    have vm : modalCurlRow s k b ∈ secantRows s k :=
      modal_row_mem s k β hβ' _ (by simp [modalRows,found])
    have pg : (d.bounds q).ampGradW β y = (decodeChartBound b.gradient raw).eval A y := by
      change (decodeAmplitude s.weights.bounds raw HarmonicLayout.gradient β).eval A y = _
      simp [decodeAmplitude,found]
    have pv : (d.bounds q).ampVort β y = (decodeChartBound b.vorticity raw).eval A y := by
      change (decodeAmplitude s.weights.bounds raw HarmonicLayout.vorticity β).eval A y = _
      simp [decodeAmplitude,found]
    have g := envelopeRow s k cw (Reduction.modalGradientIncrements s b.label) b.gradient
      (k.gradientCurvature b.label) σ y gm
    have v := envelopeRow s k cw (Reduction.modalCurlIncrements s b.label) b.vorticity
      (k.modalCurlCurvature b.label) σ y vm
    have u := envelopeRow s k cw (Reduction.physicalCurlIncrements s) s.weights.bounds.supVorticity
      k.physicalCurlCurvature σ y List.mem_cons_self
    refine Reduction.referenceSecantBounds modes regular agree velocity s (baseWitness s p ce) reps D count B
      q β σ y (radius k) (k.gradientCurvature β) (k.modalCurlCurvature β) k.physicalCurlCurvature
      (radius_pos k) ?_ ?_ u
    · change SecantChecks (Reduction.modalGradientIncrements s β) w.val σ y (radius k)
        ((d.bounds q).ampGradW β y) (k.gradientCurvature β : ℝ)
      rw [pg]
      rw [label] at g
      exact g
    · change SecantChecks (Reduction.modalCurlIncrements s β) w.val σ y (radius k)
        ((d.bounds q).ampVort β y) (k.modalCurlCurvature β : ℝ)
      rw [pv]
      rw [label] at v
      exact v
  refine ⟨fun q β hβ σ y => (all q β hβ σ y).1, fun q β hβ σ y => (all q β hβ σ y).2.1, ?_⟩
  intro q σ y
  have zero : (0 : Label) ∈ (d.bounds q).harmonics := by
    rw [harmonicCatalog_eq]
    exact Finset.mem_biUnion.mpr ⟨0,Finset.mem_insert_self _ _,by simp⟩
  exact (all q 0 zero σ y).2.2

end
end AlpogeBuckmaster.Translation.WeightEnclosure.Cumulative
