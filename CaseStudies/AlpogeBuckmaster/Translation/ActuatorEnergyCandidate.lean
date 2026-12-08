import Certificate.ActuatorEnergyCandidate
import Translation.ActuatorEnergy
import Translation.AppendBlock
import Auxiliary.CertificateScalarsTwist

namespace AlpogeBuckmaster.Translation.ActuatorEnergyCandidate
open NumericalCertificates RealNode ComplexNode Breakdown Breakdown.CertCell
open Breakdown.CertCell.GivenShape
open private pull from Certificate.AppendBlock
open private baseArgs_eval pull_mem one from Translation.AppendBlock
open private sampleChecks from Certificate.ActuatorEnergyCandidate
open private shiftInput_eval from Translation.CellConstants

noncomputable section

def shapeData (s : RowActuators.Layout n) (shapeView : TensorMap [CVec a] [ShapeCandidate.Data s])
    (w : Tensor (Data s a)) : Tensor (ShapeCandidate.Data s) :=
  ((shapeView.eval (.cons (AppendBlock.baseData (arity s) w) .nil))).get .here

private theorem shapeInput_eval (s : RowActuators.Layout n)
    (shapeView : TensorMap [CVec a] [ShapeCandidate.Data s]) (w : Tensor (Data s a)) :
    (shapeInput s shapeView).eval (.cons w .nil) = .cons (shapeData s shapeView w) .nil := by
  rw [shapeInput, TensorMap.pipeMaps_eval, one (AppendBlock.prefixMap a _ |>.eval _), one (shapeView.eval _)]
  rfl

abbrev rowData (s : RowActuators.Layout n)
    (shapeView : TensorMap [CVec a] [ShapeCandidate.Data s]) (w : Tensor (Data s a)) :=
  ShapeCandidate.baseData s (shapeData s shapeView w)

private theorem rows_eval (s : RowActuators.Layout n)
    (shapeView : TensorMap [CVec a] [ShapeCandidate.Data s]) (w : Tensor (Data s a)) :
    ((shapeInput s shapeView).pipeMaps (ShapeCandidate.baseInput s)).eval (.cons w .nil) =
      .cons (rowData s shapeView w) .nil := by
  rw [TensorMap.pipeMaps_eval, shapeInput_eval]
  rfl

theorem radius_eq (s : RowActuators.Layout n)
    (shapeView : TensorMap [CVec a] [ShapeCandidate.Data s]) (w : Tensor (Data s a)) :
    ActuatorSupport.supportRadius (supportLayout s shapeView) w =
      ActuatorSupport.supportRadius (RowActuators.supportLayout s) (rowData s shapeView w) := by
  unfold ActuatorSupport.supportRadius
  change (((_ : TensorMap [Data s a] [R0]).eval (.cons w .nil)).get .here) _ = _
  rw [supportLayout, TensorMap.pipeMaps_eval, rows_eval]

private theorem field_eval (s : RowActuators.Layout n)
    (shapeView : TensorMap [CVec a] [ShapeCandidate.Data s]) (w : Tensor (Data s a)) (i : Fin (arity s)) :
    ((supportLayout s shapeView).field i).eval (.cons w .nil) =
      ((RowActuators.supportLayout s).field i).eval (.cons (rowData s shapeView w) .nil) := by
  change (((shapeInput s shapeView).pipeMaps (ShapeCandidate.baseInput s)).pipeMaps
    ((RowActuators.supportLayout s).field i)).eval (.cons w .nil) = _
  rw [TensorMap.pipeMaps_eval, rows_eval]

private theorem bound_eval (s : RowActuators.Layout n)
    (shapeView : TensorMap [CVec a] [ShapeCandidate.Data s]) (w : Tensor (Data s a)) (o : Coord []) :
    ((bound s shapeView).eval (.cons w .nil)).get .here o =
      CertificateScalars.value s (shapeData s shapeView w) .actuatorBound := by
  rw [bound, ActuatorEnergy.boundInput_eval, TensorMap.pipeMaps_eval, shapeInput_eval, shiftInput_eval]
  rfl

attribute [local irreducible] Region.Mem

/-- Recover the base witness with the unchanged data prefix and test domain. -/
def baseWitness (s : RowActuators.Layout n) (shapeView : TensorMap [CVec a] [ShapeCandidate.Data s])
    (base : Certificate (CVec a) (Tests s)) (w : (extend s shapeView base).witness) : base.witness :=
  ⟨AppendBlock.baseData (arity s) w.val, fun xs hp => by
    have args := baseArgs_eval w.val xs
    have pre : (extend s shapeView base).premise.Mem w.val xs := (pull_mem _ _ _ _ _ _ args).mpr hp
    have pass := w.property xs pre
    simp only [extend, Region.inter_mem] at pass
    exact (pull_mem _ _ _ _ _ _ args).mp pass.1⟩

def tests (s : RowActuators.Layout n) (ε t : ℝ) (y : Space) : Tuple Tensor (Tests s) :=
  .cons (fun _ => ε) (.cons (fun _ => 0) (.cons (fun _ => 0) (.cons (fun _ => 0)
    (.cons (fun _ => 0) (.cons (fun _ => t) (.cons (ShiftEnclosure.vectorTensor y) (.cons (fun _ => 0) .nil)))))))

/-- Every energy test must lie in the base certificate's admitted domain. -/
def AdmitsSamples (s : RowActuators.Layout n) (base : Certificate (CVec a) (Tests s))
    (w : Tensor (CVec a)) : Prop :=
  ∀ ε > 0, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y, base.premise.Mem w (tests s ε t y)

private theorem sampleArgs_eval (s : RowActuators.Layout n) (w : Tensor (Data s a))
    (ε t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (y : Space) :
    (sampleArgs s a).eval (.cons w (tests s ε t y)) = .cons w
      (.cons (fun _ => ε) (.cons (fun _ => t) (.cons (ShiftEnclosure.vectorTensor y) .nil))) := by
  have phase : (fun _ : Coord [] => ∑ _ : Coord [],
      (Real.sqrt (t ^ 2) - Real.sqrt ((t - ((1 : ℤ) : ℝ)) ^ 2) + ((1 : ℤ) : ℝ)) / ((2 : ℤ) : ℝ))
      = (fun _ : Coord [] => t) := by
    funext u
    simp [Coord, Real.sqrt_sq_eq_abs, abs_of_nonneg ht.1, abs_of_nonpos (sub_nonpos.mpr ht.2)]
    ring
  exact congrArg (fun (p : Tensor R0) =>
    Tuple.cons w (.cons (a := R0) (fun _ => ε) (.cons p (.cons (ShiftEnclosure.vectorTensor y) .nil)))) phase

private theorem fold_mem {ι : Type} {P : TensorTy} {T : List TensorTy}
    (base : Region P T) (checks : ι → Region P T) (w : Tensor P) (xs : Tuple Tensor T)
    (ids : List ι) (h : (ids.foldr (fun i r => (checks i).inter r) base).Mem w xs) :
    base.Mem w xs ∧ ∀ i ∈ ids, (checks i).Mem w xs := by
  induction ids with
  | nil => exact ⟨h, by simp⟩
  | cons i ids ih =>
    obtain ⟨head, tail⟩ := (Region.inter_mem _ _ _ _).mp h
    obtain ⟨pass, rest⟩ := ih tail
    exact ⟨pass, fun j hj => (List.mem_cons.mp hj).elim (fun eq => eq ▸ head) (rest j)⟩

/-- Recover the radius, actuator-bound column, and all field checks through
the same shape view as the existing candidate. -/
def checks_of_witness (s : RowActuators.Layout n) (shapeView : TensorMap [CVec a] [ShapeCandidate.Data s])
    (base : Certificate (CVec a) (Tests s)) (w : (extend s shapeView base).witness)
    (F : GivenShapeEntry (arity s)) {act : Fin (arity s) → ℝ → Space → Space}
    (actual : ∀ i,
      let entry := ActuatorSupport.shapeEntry (RowActuators.supportLayout s) (rowData s shapeView w.val) F
      act i = shapeInfoField (entry.actuatorParams i) (entry.actuators i))
    (agree : ∀ i, ProfileField.AgreesWithPaper ((RowActuators.supportLayout s).chart i)
      (((RowActuators.supportLayout s).members i).map ProfileField.CompactMember.rep)
      ((((RowActuators.supportLayout s).field i).eval (.cons (rowData s shapeView w.val) .nil)).get .here))
    (admitted : AdmitsSamples s base (baseWitness s shapeView base w).val) :
    ActuatorEnergy.Checks (ActuatorSupport.supportRadius (RowActuators.supportLayout s) (rowData s shapeView w.val))
      (CertificateScalars.value s (shapeData s shapeView w.val) .actuatorBound) act := by
  let layout := supportLayout s shapeView
  let height := AppendBlock.suffixMap a (arity s)
  let bnd := bound s shapeView
  have all (ε t : ℝ) (hε : 0 < ε) (ht : t ∈ Set.Icc (0 : ℝ) 1) (y : Space) :
      (sampleChecks s shapeView).Mem w.val (tests s ε t y) := by
    let xs := tests s ε t y
    have args := baseArgs_eval w.val xs
    have hp : (extend s shapeView base).premise.Mem w.val xs :=
      (pull_mem _ _ _ _ _ _ args).mpr (admitted ε hε t ht y)
    have h := w.property xs hp
    simp only [extend, Region.inter_mem] at h
    exact h.2
  have budget (ε : ℝ) (hε : 0 < ε) :
      (ActuatorEnergy.budgetCheck layout height bnd).Mem w.val (.cons (fun _ => ε) .nil) := by
    have h := all ε 0 hε (by norm_num) 0
    unfold sampleChecks at h
    have pass := (fold_mem _ _ _ _ _ h).1
    exact (pull_mem _ _ _ _ _ _ rfl).mp pass
  have sample (i : Fin (arity s)) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (y : Space)
      (_hy : y ∈ Metric.closedBall (0 : Space) (ActuatorSupport.supportRadius layout w.val))
      (ε : ℝ) (hε : 0 < ε) :
      (ActuatorEnergy.sampleCheck layout height i).Mem w.val
        (.cons (fun _ => ε) (.cons (fun _ => t) (.cons (ShiftEnclosure.vectorTensor y) .nil))) := by
    have h := all ε t hε ht y
    unfold sampleChecks at h
    have pass := (fold_mem _ _ _ _ _ h).2 i (List.mem_finRange i)
    exact (pull_mem _ _ _ _ _ _ (sampleArgs_eval s w.val ε t ht y)).mp pass
  have actual' (i : Fin (arity s)) :
      act i = shapeInfoField ((ActuatorSupport.shapeEntry layout w.val F).actuatorParams i)
        ((ActuatorSupport.shapeEntry layout w.val F).actuators i) := by
    simp only [ActuatorSupport.shapeEntry, ActuatorSupport.shapeEntryFromReference] at actual ⊢
    change act i = shapeInfoField (ProfileField.shapeParams _ _ (((layout.field i).eval (.cons w.val .nil)).get .here))
      (ProfileField.givenJets _ _ (((layout.field i).eval (.cons w.val .nil)).get .here)).model
    rw [show ((layout.field i).eval (.cons w.val .nil)) = _ from field_eval s shapeView w.val i]
    exact actual i
  have agree' (i : Fin (arity s)) :
      ProfileField.AgreesWithPaper (layout.chart i) ((layout.members i).map ProfileField.CompactMember.rep)
        (((layout.field i).eval (.cons w.val .nil)).get .here) := by
    rw [show ((layout.field i).eval (.cons w.val .nil)) = _ from field_eval s shapeView w.val i]
    exact agree i
  have checks := ActuatorEnergy.checks_of_packed layout w.val height bnd budget
    (ActuatorEnergy.samples_of_packed layout w.val height F actual' agree' sample)
  rw [show ActuatorSupport.supportRadius layout w.val = _ from radius_eq s shapeView w.val,
    show ((bnd.eval (.cons w.val .nil)).get .here) _ = _ from bound_eval s shapeView w.val _] at checks
  exact checks

end

end AlpogeBuckmaster.Translation.ActuatorEnergyCandidate
