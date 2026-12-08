import Certificate.InstanceDataModelCandidate
import Translation.GivenCandidateData
import Translation.AppendBlock
import Translation.InstanceDataModel

namespace AlpogeBuckmaster.Translation.ModelCandidate
open NumericalCertificates RealNode Breakdown Breakdown.CertCell
open Breakdown.CertCell.CellCalculus (IsPeriodModel)
open private pull from Certificate.AppendBlock
open private baseArgs_eval pull_mem from Translation.AppendBlock
open private shapeArgs_eval from Translation.ShapeCandidateData
noncomputable section

def baseData (s : Layout n) (w : Tensor (Data s)) : Tensor (GivenCandidate.Data s.base) :=
  AppendBlock.baseData (modelWidth s) w

def modelData (s : Layout n) (w : Tensor (Data s)) : Tensor (InstanceModel.Data s.model) :=
  ((modelInput s).eval (.cons w .nil)).get .here


/-- The complex suffix retains both parts of every polynomial coefficient. -/
theorem modelData_entry (s : Layout n) (w : Tensor (Data s)) (i : Fin (modelWidth s)) :
    modelData s w (vecCoord i) = w (vecCoord ⟨baseWidth s+i.val, by have := i.isLt; omega⟩) := by
  let j : Fin (baseWidth s+modelWidth s) := ⟨baseWidth s+i.val, by have := i.isLt; omega⟩
  change (∑ u : Coord [baseWidth s+modelWidth s],
    (((if (u 0).val-((baseWidth s : ℤ)+i.val)=0 then 1 else 0 : ℤ) : ℝ) : ℂ) * w u) = w (vecCoord j)
  rw [sumVector]
  change (∑ u : Fin (baseWidth s+modelWidth s),
    (((if u.val-((baseWidth s : ℤ)+i.val)=0 then 1 else 0 : ℤ) : ℝ) : ℂ) * w (vecCoord u)) = w (vecCoord j)
  rw [Finset.sum_eq_single j]
  · simp [j]
  · intro u _ hu
    have ne : (u.val : ℤ)-((baseWidth s : ℤ)+i.val) ≠ 0 := by
      intro h
      apply hu
      apply Fin.ext
      change u.val = baseWidth s+i.val
      omega
    simp [ne]
  · simp

def cellData (s : Layout n) (w : Tensor (Data s)) : Tensor (GivenCandidate.CellData s.base) :=
  AppendBlock.baseData (GivenCandidate.scaledWidth s.base) (baseData s w)

private theorem single {t : TensorTy} (x : Tuple Tensor [t]) :
    x = .cons (x.get .here) .nil := by
  cases x with | cons v tail => cases tail; rfl

private theorem modelArgs_eval (s : Layout n) (w : Tensor (Data s))
    (ε : Tensor R0) (xs : Tuple Tensor (Tests s).tail) :
    (modelArgs s).eval (.cons w (.cons ε xs)) = .cons (modelData s w) (.cons ε .nil) := by
  rw [modelArgs, TensorMap.pairMaps_eval, TensorMap.pipeMaps_eval]
  change ((modelInput s).eval (.cons w .nil)).append (.cons ε .nil) = _
  rw [single ((modelInput s).eval _)]
  rfl

attribute [local irreducible] Region.Mem

def baseWitness (s : Layout n) (w : (certificate s).witness) : (GivenCandidate.certificate s.base).witness :=
  ⟨baseData s w.val, fun xs hp => by
    have args := baseArgs_eval (a := baseWidth s) (b := modelWidth s) w.val xs
    have pre : (certificate s).premise.Mem w.val xs := (pull_mem _ _ _ _ _ _ args).mpr hp
    have pass := w.property xs pre
    simp only [certificate, Region.inter_mem] at pass
    exact (pull_mem _ _ _ _ _ _ args).mp pass.1⟩


private def cellWitness (s : Layout n) (w : (certificate s).witness) :
    (CellConstants.certificate s.base).witness := by
  let base := baseWitness s w
  refine ⟨cellData s w.val, fun xs hp => ?_⟩
  have args := baseArgs_eval (a := GivenCandidate.cellWidth s.base)
    (b := GivenCandidate.scaledWidth s.base) (baseData s w.val) xs
  have pre : (GivenCandidate.certificate s.base).premise.Mem base.val xs :=
    (pull_mem _ _ _ _ _ _ args).mpr hp
  have pass := base.property xs pre
  simp only [GivenCandidate.certificate, Region.inter_mem] at pass
  exact (pull_mem _ _ _ _ _ _ args).mp pass.1

private def tests (s : Layout n) (ε : Tensor R0) (q : Tensor (Vec s.base.rowShift.shift.chart.parameters)) :
    Tuple Tensor (Tests s) :=
  .cons ε (.cons (fun _ => 0) (.cons (fun _ => 0) (.cons (fun _ => 0) (.cons q
    (.cons (fun _ => 0) (.cons (fun _ => 0) (.cons (fun _ => 0) .nil)))))))

private theorem pretest (s : Layout n) (w : Tensor (Data s)) (ε : Tensor R0)
    (q : Tensor (Vec s.base.rowShift.shift.chart.parameters)) (hε : ∀ u, 0 < ε u) :
    (certificate s).premise.Mem w (tests s ε q) := by
  have checked : (CellConstants.certificate s.base).premise.Mem (cellData s w) (tests s ε q) := by
    unfold Region.Mem
    change (∀ u, 0 < ε u) ∧ True
    exact ⟨hε, trivial⟩
  have cell := baseArgs_eval (a := GivenCandidate.cellWidth s.base)
    (b := GivenCandidate.scaledWidth s.base) (baseData s w) (tests s ε q)
  have base : (GivenCandidate.certificate s.base).premise.Mem (baseData s w) (tests s ε q) :=
    (pull_mem _ _ _ _ _ _ cell).mpr checked
  exact (pull_mem _ _ _ _ _ _
    (baseArgs_eval (a := baseWidth s) (b := modelWidth s) w _)).mpr base

def modelWitness (s : Layout n) (w : (certificate s).witness) : (InstanceModel.certificate s.model).witness := by
  refine ⟨modelData s w.val, ?_⟩
  intro xs pre
  cases xs with | cons ε tail =>
    cases tail
    have hε : ∀ u, 0 < ε u := by
      unfold Region.Mem at pre
      exact pre.1
    let input := tests s ε (fun _ => 0)
    have pass := w.property input (pretest s w.val ε (fun _ => 0) hε)
    simp only [certificate, Region.inter_mem] at pass
    exact (pull_mem _ _ _ _ _ _ (modelArgs_eval s w.val ε _)).mp pass.2.1

private theorem inversePeriodArgs_eval (s : Layout n) (w : Tensor (Data s))
    (ε : Tensor R0) (q : Tensor (Vec s.base.rowShift.shift.chart.parameters)) :
    let t := s.base.rowShift.shift
    let v := ShapeCandidate.shapeData s.base (cellData s w)
    (inversePeriodArgs s).eval (.cons w (tests s ε q)) =
      (ShapeValues.frequency t).eval (.cons v
        ((ShiftEnclosure.projectSeed t).eval (.cons (ShapeValues.shiftData t v) (.cons q .nil)))) := by
  intro t v
  let xs := tests s ε q
  let ys : Tuple Tensor (ShapeValues.Tests t) :=
    .cons ε (.cons q (.cons (fun _ => 0) (.cons (fun _ => 0) (.cons (fun _ => 0) .nil))))
  let pre := AppendBlock.baseArgs (baseWidth s) (modelWidth s) (Tests s)
  let cell := AppendBlock.baseArgs (GivenCandidate.cellWidth s.base) (GivenCandidate.scaledWidth s.base) (Tests s)
  let shape := ShapeCandidate.shapeArgs s.base
  let project := ShapeValues.projectedArgs t
  let freq := ShapeValues.frequency t
  have hpre : pre.eval (.cons w xs) = .cons (baseData s w) xs :=
    baseArgs_eval w xs
  have hcell : cell.eval (.cons (baseData s w) xs) = .cons (cellData s w) xs :=
    baseArgs_eval (baseData s w) xs
  have hshape : shape.eval (.cons (cellData s w) xs) = .cons v ys :=
    shapeArgs_eval s.base (cellData s w) ε (fun _ => 0) (fun _ => 0) (fun _ => 0) q
      (fun _ => 0) (fun _ => 0) (fun _ => 0)
  have hproject : project.eval (.cons v ys) =
      .cons v ((ShiftEnclosure.projectSeed t).eval (.cons (ShapeValues.shiftData t v) (.cons q .nil))) := by
    change (ShapeValues.projectedArgs t).eval (.cons v ys) = _
    unfold ShapeValues.projectedArgs
    rw [TensorMap.pairMaps_eval, TensorMap.pipeMaps_eval]
    rfl
  have hleft : (pre.pipeMaps cell).eval (.cons w xs) = .cons (cellData s w) xs :=
    (TensorMap.pipeMaps_eval pre cell _).trans ((congrArg cell.eval hpre).trans hcell)
  have hright : (shape.pipeMaps (project.pipeMaps freq)).eval (.cons (cellData s w) xs) = _ :=
    (TensorMap.pipeMaps_eval shape _ _).trans ((congrArg (project.pipeMaps freq).eval hshape).trans
      ((TensorMap.pipeMaps_eval project freq _).trans (congrArg freq.eval hproject)))
  exact (TensorMap.pipeMaps_eval (pre.pipeMaps cell) (shape.pipeMaps (project.pipeMaps freq)) _).trans
    ((congrArg (shape.pipeMaps (project.pipeMaps freq)).eval hleft).trans hright)

/-- Keep the existing given-field decoder and install the additional model
tables on its decoded mesh. -/
def decodedData (s : Layout n) (w : Tensor (Data s)) (reps : Finset (ℤ × ℤ))
    (D : CellLayerData s.base.rowShift.shift.chart.parameters C nE nM) (count : D.mesh.count = n) :
    CellLayerData s.base.rowShift.shift.chart.parameters C nE nM :=
  InstanceModel.withModel s.model (modelData s w) (GivenCandidate.decodedData s.base (cellData s w) reps D count) rfl

/-- Model installation commutes with the given-field decoder. Its existing
soundness theorem can therefore run with the installed model as ambient data. -/
theorem decodedData_install (s : Layout n) (w : Tensor (Data s)) (reps : Finset (ℤ × ℤ))
    (D : CellLayerData s.base.rowShift.shift.chart.parameters C nE nM) (count : D.mesh.count = n) :
    decodedData s w reps D count =
      GivenCandidate.decodedData s.base (cellData s w) reps
        (InstanceModel.withModel s.model (modelData s w) D count) count := by
  cases D
  dsimp only at count
  subst n
  rfl

theorem model_facts (s : Layout n) (w : Tensor (Data s)) (reps : Finset (ℤ × ℤ))
    (D : CellLayerData s.base.rowShift.shift.chart.parameters C nE nM) (count : D.mesh.count = n) :
    InstanceModel.ModelFacts (decodedData s w reps D count) :=
  InstanceModel.model_facts s.model (modelData s w) _ rfl

attribute [local irreducible] InstanceModel.periodCheck ShapeCandidate.shapeData ShiftEnclosure.projectSeed
  ShapeValues.frequency ShapeValues.shiftData RowActuators.shiftTable cellData modelData

/-- The model's period error holds on the actual parameter domain of the
decoded candidate, with the same inverse period used by the given field. -/
theorem period_model (s : Layout n) (w : (certificate s).witness) (reps : Finset (ℤ × ℤ))
    (D : CellLayerData s.base.rowShift.shift.chart.parameters C nE nM) (count : D.mesh.count = n) :
    let d := decodedData s w.val reps D count
    ∀ K, IsPeriodModel d.cert.params d.cert.period d.model.periodInverse (d.modelErrors K).periodInverse := by
  intro d
  let base := GivenCandidate.decodedData s.base (cellData s w.val) reps D count
  apply (InstanceModel.period_model_iff s.model (modelData s w.val) base rfl).mp
  intro q hq ε hε
  let t := s.base.rowShift.shift
  let v := ShapeCandidate.shapeData s.base (cellData s w.val)
  let shape := ShapeCandidate.shapeWitness s.base (CellConstants.shapeWitness s.base (cellWitness s w))
  let shift := ShapeValues.shiftWitness t shape
  have aligned : shift.val = ShapeValues.shiftData t v := by
    rfl
  have hq' : q ∈ (ShiftEnclosure.withParameters t shift.val D.cert).params := by
    rw [aligned]
    change q ∈ (ShiftEnclosure.withParameters t
      (ShapeValues.shiftData t (ShapeCandidate.shapeData s.base (cellData s w.val))) D.cert).params
    rw [ShapeCandidate.shift_eq]
    exact hq
  have hit : q ∈ Set.range (fun (z : Fin t.chart.parameters → ℝ) i =>
      ((ShiftEnclosure.projectSeed t).eval (.cons shift.val (.cons (fun u => z (u 0)) .nil))).get
        .here (vecCoord i)) := by
    rw [ShiftEnclosure.range_projectSeed t shift]
    exact hq'
  obtain ⟨z,hz⟩ := hit
  let seed : Tensor (Vec t.chart.parameters) := fun u => z (u 0)
  let input := tests s (fun _ => ε) seed
  let projected := (ShiftEnclosure.projectSeed t).eval (.cons shift.val (.cons seed .nil))
  have query : projected = .cons (fun u => q (u 0)) .nil := by
    refine (single projected).trans (congrArg (fun v : Tensor (Vec t.chart.parameters) => Tuple.cons v .nil) ?_)
    funext u
    have hu : vecCoord (u 0) = u := by
      funext i
      exact Fin.cases rfl (fun j => Fin.elim0 j) i
    exact (congrArg (projected.get .here) hu).symm.trans (congrFun hz (u 0))
  let freq := (ShapeValues.frequency t).eval (.cons v (.cons (fun u => q (u 0)) .nil))
  have freq_eq : freq = .cons (fun _ => 1 / base.cert.period q) .nil := by
    refine (single freq).trans (congrArg (fun z : Tensor R0 => Tuple.cons z .nil) ?_)
    funext u
    have hu : u = (fun i => Fin.elim0 i) := by funext i; exact Fin.elim0 i
    rw [hu]
    change freq.get .here (fun i => Fin.elim0 i) = 1 / ShapeValues.periodAt t v q
    simp [ShapeValues.periodAt, freq]
  have pass := w.property input (pretest s w.val (fun _ => ε) seed (fun _ => hε))
  simp only [certificate, Region.inter_mem] at pass
  have test := pass.2.2
  unfold Region.Mem at test
  change allPositive [[n]]
    ((((modelArgs s).pairMaps (inversePeriodArgs s)).pipeMaps (InstanceModel.periodCheck s.model)).eval
      (.cons w.val input)) at test
  simp only [TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval] at test
  rw [show input = tests s (fun _ => ε) seed from rfl, inversePeriodArgs_eval, ← aligned] at test
  change allPositive [[n]] ((InstanceModel.periodCheck s.model).eval
    (((modelArgs s).eval (.cons w.val input)).append ((ShapeValues.frequency t).eval (.cons v projected)))) at test
  rw [query] at test
  change allPositive [[n]] ((InstanceModel.periodCheck s.model).eval
    (((modelArgs s).eval (.cons w.val input)).append freq)) at test
  have args : (modelArgs s).eval (.cons w.val input) =
      .cons (modelData s w.val) (.cons (fun _ => ε) .nil) :=
    modelArgs_eval s w.val (fun _ => ε) _
  rw [args, freq_eq] at test
  exact test

end
end AlpogeBuckmaster.Translation.ModelCandidate
