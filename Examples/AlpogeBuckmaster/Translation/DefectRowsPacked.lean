import Certificate.DefectRowsPacked
import Translation.DefectRowsNormalized
import Translation.ReductionActuatorPairingBound

namespace AlpogeBuckmaster.Translation.DefectRowsPacked
open NumericalCertificates RealNode Breakdown Breakdown.CertCell MeasureTheory
open OffsetEnclosure (scalar scalarCoord)
open ShiftEnclosure (vectorTensor)
open private ballProjection_eq from Translation.ReductionActuatorPairingBound
open private ballProjection from Certificate.OffsetEnclosurePairs
open private testArgs from Auxiliary.CreditTestForm
open private one from Translation.AppendBlock
open private head suffix slack time from Certificate.DefectRowsPacked
open private withInputs inputRefs liftRefs withBound from NumericalCertificates.DSL
noncomputable section

attribute [local irreducible] Region.Mem

private def read (m : TensorMap [P] [Q]) (w : Tensor P) : Tensor Q :=
  (m.eval (.cons w .nil)).get .here

def cap (b : Tensor (Block rows terms)) (a : Fin rows) : ℝ :=
  read (capTable rows terms) b (vecCoord a)

def coefficients (b : Tensor (Block rows terms)) (a : Fin rows) : Tensor (CellIntegral.Coeff terms) :=
  ((rowTable terms a).eval (.cons b .nil)).get .here

def error (b : Tensor (Block rows terms)) (a : Fin rows) : ℝ :=
  ((rowTable terms a).eval (.cons b .nil)).get (.next .here) scalarCoord

private theorem cap_eq (b : Tensor (Block rows terms)) (a : Fin rows) :
    ((rowTable terms a).eval (.cons b .nil)).get (.next (.next .here)) = scalar (cap b a) := by
  funext o
  rw [show ((rowTable terms a).eval (.cons b .nil)).get (.next (.next .here)) o =
    (ShiftEnclosure.readAt .here (rowOffset terms a)).eval (.cons b .nil) o from rfl,
    ShiftEnclosure.readAt_eval]
  change ShiftEnclosure.packedEntry b 0 (rowOffset terms a) =
    ∑ u : Coord [width rows terms],
      (((if ((u 0).val : ℤ) - ((rows * rows : ℕ) + a.val * (terms + 2) : ℤ) = 0
         then 1 else 0 : ℤ) : ℝ) * b u)
  unfold rowOffset
  push_cast
  simpa [ShiftEnclosure.packedEntry, vectorEntry] using
    (sum_delta_vector b (rows * rows + a.val * (terms + 2))).symm

private theorem scalar_eta (v : Tensor R0) : v = scalar (v scalarCoord) :=
  funext fun _o => congrArg v (funext fun i => Fin.elim0 i)

private theorem rowTable_eval (b : Tensor (Block rows terms)) (a : Fin rows) :
    (rowTable terms a).eval (.cons b .nil) =
      .cons (coefficients b a) (.cons (scalar (error b a)) (.cons (scalar (cap b a)) .nil)) := by
  have he : ((rowTable terms a).eval (.cons b .nil)).get (.next .here) = scalar (error b a) :=
    scalar_eta _
  have eta (v : Tuple Tensor [CellIntegral.Coeff terms, R0, R0]) : v =
      .cons (v.get .here) (.cons (v.get (.next .here)) (.cons (v.get (.next (.next .here))) .nil)) := by
    cases v with | cons x v =>
    cases v with | cons y v =>
    cases v with | cons z v =>
    cases v
    rfl
  calc
    _ = .cons (coefficients b a) (.cons (((rowTable terms a).eval (.cons b .nil)).get (.next .here))
        (.cons (((rowTable terms a).eval (.cons b .nil)).get (.next (.next .here))) .nil)) := eta _
    _ = _ := by rw [he, cap_eq]

private theorem scalar_read (m : TensorMap [P] [R0]) (w : Tensor P) :
    m.eval (.cons w .nil) = .cons (scalar (read m w scalarCoord)) .nil := by
  refine (one _).trans (congrArg (fun f => Tuple.cons f .nil) ?_)
  exact scalar_eta _

def query (b : Tensor (Block rows terms)) (x : Fin rows → ℝ)
    (q : Fin k → ℝ) (t : ℝ) (y : Space) (ε : ℝ) : Tuple Tensor (QueryTests k rows terms) :=
  .cons b (.cons (scalar ε) (.cons (fun o => x (o 0)) (.cons (fun o => q (o 0))
    (.cons (scalar t) (.cons (vectorTensor y) .nil)))))

variable {D : CellLayerData k C nE nM}

/-- Exact readings of the linked finite programs on the shared parent data. -/
structure Matches (L : Layout P k D.cert.rowCount) (w : Tensor P)
    (defect : (Fin k → ℝ) → ℝ → Space → Space) : Prop where
  gram : read L.gram w = DefectRows.finiteGeneratorGram D
  radius : read L.radius w scalarCoord = DefectRows.meshRadius D.mesh
  scale : read L.scale w scalarCoord = D.cert.rowBound
  bound : ∀ q, read L.bound w scalarCoord = D.cert.defectRowBound q
  defect : ∀ q t y, L.defect.eval (.cons w (.cons (fun o => q (o 0))
        (.cons (scalar t) (.cons (vectorTensor y) .nil)))) = .cons (vectorTensor (defect q t y)) .nil
  generator : ∀ a t y, (L.generator a).eval (.cons w (.cons (scalar t) (.cons (vectorTensor y) .nil))) =
      .cons (vectorTensor (D.rows.generatorField D.mesh.box D.azimuthOrder a t y)) .nil

private theorem project_eval (L : Layout P k rows) (w : Tensor P) (b : Tensor (Block rows terms))
    (x : Fin rows → ℝ) (q : Fin k → ℝ) (t : ℝ) (y : Space) (ε : ℝ)
    (hy : y ∈ Metric.closedBall (0 : Space) (read L.radius w scalarCoord)) :
    (projectBall L terms).eval (.cons w (query b x q t y ε)) = .cons w (query b x q t y ε) := by
  rw [projectBall, TensorMap.pairMaps_eval, TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval]
  simp only [query, head, withInputs, inputRefs, liftRefs, TensorMap.pipeMaps_eval,
    TensorMap.eval, selectTensors, Tuple.get]
  rw [scalar_read L.radius w]
  have eq : ballProjection.eval ((Tuple.cons (scalar (read L.radius w scalarCoord)) .nil).append
      (.cons (vectorTensor y) .nil)) = .cons (vectorTensor y) .nil := ballProjection_eq _ _ hy
  rw [eq]
  rfl

private theorem point_eval (L : Layout P k D.cert.rowCount) (w : Tensor P)
    {defect : (Fin k → ℝ) → ℝ → Space → Space} (h : Matches (D := D) L w defect)
    (b : Tensor (Block D.cert.rowCount terms)) (x : Fin D.cert.rowCount → ℝ) (q t y ε)
    (a : Fin D.cert.rowCount) :
    (OffsetEnclosure.pairResidual.eval ((pointArgs L terms a).eval (.cons w (query b x q t y ε)))).get
        .here scalarCoord =
      OffsetEnclosure.pairingAt (coefficients b a) t (vectorTensor (defect q t y))
        (vectorTensor (D.rows.generatorField D.mesh.box D.azimuthOrder a t y)) (error b a) ε := by
  unfold pointArgs
  simp only [TensorMap.pairMaps_eval, TensorMap.pipeMaps_eval]
  have source (v : Tensor (Block D.cert.rowCount terms)) := rowTable_eval v a
  simp only [query, suffix, slack, time, withInputs, inputRefs, liftRefs,
    TensorMap.eval, selectTensors, Tuple.get]
  rw [h.defect q t y, h.generator a t y, source b]
  rfl

private theorem cost_eval (L : Layout P k D.cert.rowCount) (w : Tensor P)
    {defect : (Fin k → ℝ) → ℝ → Space → Space} (h : Matches (D := D) L w defect)
    (b : Tensor (Block D.cert.rowCount terms)) (x : Fin D.cert.rowCount → ℝ) (q t y ε)
    (a : Fin D.cert.rowCount) :
    (OffsetEnclosure.pairBudget.eval ((costArgs L terms a).eval (.cons w (query b x q t y ε)))).get
        .here scalarCoord =
      OffsetEnclosure.pairingCost (coefficients b a) (DefectRows.meshRadius D.mesh) 0 (error b a) (cap b a) ε := by
  unfold costArgs
  simp only [TensorMap.pairMaps_eval, TensorMap.pipeMaps_eval]
  simp only [query, head, suffix, slack, withInputs, inputRefs, liftRefs,
    TensorMap.eval, selectTensors, Tuple.get]
  rw [scalar_read L.radius w, h.radius, rowTable_eval b a]
  rfl

private theorem mem_fold (w : Tensor P) (z : Tuple Tensor T) (base : Region P T)
    (r : Region P T) (rs : List (Region P T)) (mem : r ∈ rs)
    (pass : (rs.foldr Region.inter base).Mem w z) : r.Mem w z := by
  induction rs with
  | nil => simp at mem
  | cons first rest ih =>
    have h := (Region.inter_mem first (rest.foldr Region.inter base) w z).mp pass
    obtain rfl | tail := List.mem_cons.mp mem
    · exact h.1
    · exact ih tail h.2

private theorem row_mem (L : Layout P k rows) (w : Tensor P)
    (z : Tuple Tensor (QueryTests k rows terms)) (a : Fin rows)
    (pass : (allRows L terms).Mem w z) : (rowChecks L terms a).Mem w z :=
  mem_fold w z _ _ _ (List.mem_map.mpr ⟨a, List.mem_finRange a, rfl⟩) pass

private theorem positive_eval (L : Layout P k D.cert.rowCount) (w : Tensor P)
    {defect : (Fin k → ℝ) → ℝ → Space → Space} (link : Matches (D := D) L w defect)
    (b : Tensor (Block D.cert.rowCount terms)) (x : Fin D.cert.rowCount → ℝ) (q t y ε) :
    (positiveArgs L terms).eval (.cons w (query b x q t y ε)) =
      testArgs (DefectRows.finiteGeneratorGram D) x ε := by
  simp only [positiveArgs, TensorMap.pairMaps_eval, TensorMap.pipeMaps_eval]
  let tests : Tuple Tensor [Vec D.cert.rowCount, R0] :=
    .cons (fun o => x (o 0)) (.cons (scalar ε) .nil)
  change (L.gram.eval (.cons w .nil)).append tests = _
  rw [one (L.gram.eval _)]
  change (Tuple.cons (read L.gram w) _).append _ = _
  rw [link.gram]
  rfl

private theorem inverse_eval (L : Layout P k D.cert.rowCount) (w : Tensor P)
    {defect : (Fin k → ℝ) → ℝ → Space → Space} (link : Matches (D := D) L w defect)
    (b : Tensor (Block D.cert.rowCount terms)) (x : Fin D.cert.rowCount → ℝ) (q t y ε) :
    (inverseArgs L terms).eval (.cons w (query b x q t y ε)) =
      .cons (DefectRows.finiteGeneratorGram D) (.cons (read (inverse _ _) b) (.cons (scalar ε) .nil)) := by
  simp only [inverseArgs, TensorMap.pairMaps_eval, TensorMap.pipeMaps_eval]
  change ((L.gram.eval (.cons w .nil)).append ((inverse _ _).eval (.cons b .nil))).append
    (.cons (scalar ε) .nil) = _
  rw [one (L.gram.eval _), one ((inverse _ _).eval _)]
  change Tuple.cons (read L.gram w) (.cons (read (inverse _ _) b) (.cons (scalar ε) .nil)) = _
  rw [link.gram]

private theorem budget_eval (L : Layout P k D.cert.rowCount) (w : Tensor P)
    {defect : (Fin k → ℝ) → ℝ → Space → Space} (link : Matches (D := D) L w defect)
    (b : Tensor (Block D.cert.rowCount terms)) (x : Fin D.cert.rowCount → ℝ) (q t y ε)
    (q₀ : Fin k → ℝ) :
    (budgetArgs L terms).eval (.cons w (query b x q t y ε)) =
      DefectRows.normalizedBudgetArgs (read (inverse _ _) b) (cap b) D.cert.rowBound (D.cert.defectRowBound q₀) ε := by
  simp only [budgetArgs, TensorMap.pairMaps_eval, TensorMap.pipeMaps_eval]
  change ((((inverse _ _).eval (.cons b .nil)).append ((capTable _ _).eval (.cons b .nil))).append
    ((L.scale.eval (.cons w .nil)).append (L.bound.eval (.cons w .nil)))).append (.cons (scalar ε) .nil) = _
  rw [one ((inverse _ _).eval _), one ((capTable _ _).eval _), scalar_read L.scale w, scalar_read L.bound w,
    link.scale, link.bound q₀]
  have hc : read (capTable D.cert.rowCount terms) b = fun o => cap b (o 0) := by
    funext o
    apply congrArg (read (capTable D.cert.rowCount terms) b)
    funext i
    fin_cases i
    rfl
  change Tuple.cons (read (inverse _ _) b) (.cons (read (capTable _ _) b)
    (.cons (scalar D.cert.rowBound) (.cons (scalar (D.cert.defectRowBound q₀)) (.cons (scalar ε) .nil)))) = _
  rw [hc]
  rfl

private theorem positiveOne (a : Tuple Tensor [R0]) (pass : allPositive [[]] a) :
    0 < a.get .here scalarCoord := by
  cases a with | cons a xs => cases xs; exact pass.1 scalarCoord

private theorem checks_parts (L : Layout P k rows) (w : Tensor P)
    (z : Tuple Tensor (QueryTests k rows terms)) (pass : (checks L terms).Mem w z) :
    (positiveCheck L terms).Mem w z ∧ (inverseCheck L terms).Mem w z ∧
      (budgetCheck L terms).Mem w z ∧ (allRows L terms).Mem w z := by
  simpa only [checks, Region.inter_mem] using pass

attribute [local irreducible] OffsetEnclosure.pairResidual OffsetEnclosure.pairBudget
  OffsetEnclosure.pairingAt OffsetEnclosure.pairingCost pointArgs costArgs projectBall

set_option maxHeartbeats 300000 in
private theorem point_pass (L : Layout P k D.cert.rowCount) (w : Tensor P)
    {defect : (Fin k → ℝ) → ℝ → Space → Space} (link : Matches (D := D) L w defect)
    (b : Tensor (Block D.cert.rowCount terms)) (x : Fin D.cert.rowCount → ℝ)
    (q : Fin k → ℝ) (t : ℝ) (y : Space) (ε : ℝ) (a : Fin D.cert.rowCount)
    (hy : y ∈ Metric.closedBall (0 : Space) (DefectRows.meshRadius D.mesh))
    (pass : (pointCheck L terms a).Mem w (query b x q t y ε)) :
    0 < OffsetEnclosure.pairingAt (coefficients b a) t (vectorTensor (defect q t y))
      (vectorTensor (D.rows.generatorField D.mesh.box D.azimuthOrder a t y)) (error b a) ε := by
  have inside : y ∈ Metric.closedBall (0 : Space) (read L.radius w scalarCoord) := by
    rw [link.radius]
    exact hy
  have hp := project_eval L w b x q t y ε inside
  rw [Region.Mem, pointCheck, TensorMap.pipeMaps_eval, TensorMap.pipeMaps_eval, hp] at pass
  let out := OffsetEnclosure.pairResidual.eval ((pointArgs L terms a).eval (.cons w (query b x q t y ε)))
  have h : 0 < out.get .here scalarCoord := positiveOne out pass
  exact lt_of_lt_of_eq h (point_eval L w link b x q t y ε a)

private theorem cost_pass (L : Layout P k D.cert.rowCount) (w : Tensor P)
    {defect : (Fin k → ℝ) → ℝ → Space → Space} (link : Matches (D := D) L w defect)
    (b : Tensor (Block D.cert.rowCount terms)) (x : Fin D.cert.rowCount → ℝ)
    (q : Fin k → ℝ) (t : ℝ) (y : Space) (ε : ℝ) (a : Fin D.cert.rowCount)
    (pass : (costCheck L terms a).Mem w (query b x q t y ε)) :
    0 < OffsetEnclosure.pairingCost (coefficients b a) (DefectRows.meshRadius D.mesh) 0 (error b a) (cap b a) ε := by
  rw [Region.Mem, costCheck, TensorMap.pipeMaps_eval] at pass
  let out := OffsetEnclosure.pairBudget.eval ((costArgs L terms a).eval (.cons w (query b x q t y ε)))
  have h : 0 < out.get .here scalarCoord := positiveOne out pass
  exact lt_of_lt_of_eq h (cost_eval L w link b x q t y ε a)

set_option maxHeartbeats 300000 in
/-- Read the normalized bounds from the passing typed residuals of one suffix. -/
def normalizedChecks_of_pass (L : Layout P k D.cert.rowCount) (w : Tensor P)
    (b : Tensor (Block D.cert.rowCount terms)) {defect : (Fin k → ℝ) → ℝ → Space → Space}
    (link : Matches (D := D) L w defect) (project : (Fin k → ℝ) → Fin k → ℝ)
    (range : Set.range project = D.cert.params)
    (pass : ∀ x z t y ε, 0 < ε → t ∈ Set.Icc (0 : ℝ) 1 →
      (checks L terms).Mem w (query b x (project z) t y ε)) :
    DefectRows.NormalizedChecks D defect terms := by
  let test := fun x ε hε => checks_parts L w _ (pass x 0 0 0 ε hε (by simp))
  refine ⟨read (inverse _ _) b, ⟨?_, ?_⟩, cap b, coefficients b, error b, ?_, ?_, ?_⟩
  · intro x ε hε
    have h := (test x ε hε).1
    rw [Region.Mem, positiveCheck, TensorMap.pipeMaps_eval, positive_eval L w link b x (project 0) 0 0 ε] at h
    exact h
  · intro ε hε
    have h := (test 0 ε hε).2.1
    rw [Region.Mem, inverseCheck, TensorMap.pipeMaps_eval, inverse_eval L w link b 0 (project 0) 0 0 ε] at h
    exact h
  · intro q hq a t ht y hy ε hε
    obtain ⟨z,rfl⟩ := Set.mem_range.mp (range.symm ▸ hq)
    let xs := query b 0 (project z) t y ε
    have all := (checks_parts L w xs (pass 0 z t y ε hε ⟨ht.1.le,ht.2.le⟩)).2.2.2
    have h := ((Region.inter_mem (pointCheck L terms a) (costCheck L terms a) w xs).mp
      (row_mem L w xs a all)).1
    exact point_pass L w link b 0 (project z) t y ε a hy h
  · intro a ε hε
    let xs := query b 0 (project 0) 0 0 ε
    have h := ((Region.inter_mem (pointCheck L terms a) (costCheck L terms a) w xs).mp
      (row_mem L w xs a (test 0 ε hε).2.2.2)).2
    exact cost_pass L w link b 0 (project 0) 0 0 ε a h
  · intro q _ ε hε
    have h := (test 0 ε hε).2.2.1
    rw [Region.Mem, budgetCheck, TensorMap.pipeMaps_eval, budget_eval L w link b 0 (project 0) 0 0 ε q] at h
    exact h

end
end AlpogeBuckmaster.Translation.DefectRowsPacked
