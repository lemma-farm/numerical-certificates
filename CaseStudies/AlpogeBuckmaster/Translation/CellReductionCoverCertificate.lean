import Translation.CellReductionJoin
import Translation.ModeCoverPieceReplay
import Certificate.ModeCoverNativeChecks
import Certificate.ModeCoverPackedPieces
import Certificate.CellReductionCoverLabels
import Translation.CoefficientCoverReplay

namespace AlpogeBuckmaster.Translation.CellReduction
open NumericalCertificates RealNode
noncomputable section

/-- A finite list of tests whose query types may differ and whose
coefficient tensor is shared. -/
abbrev SharedRows (P : TensorTy) := List (Σ T : List TensorTy, Certificate P T)

def SharedRows.Tests : SharedRows P → List TensorTy
  | [] => []
  | row :: rest => JointTests row.1 (Tests rest)

def SharedRows.certificate : (rows : SharedRows P) → Certificate P rows.Tests
  | [] => ⟨⟨[],.ret .nil⟩, ⟨[],.ret .nil⟩⟩
  | row :: rest => join (identityView P) (identityView P) row.2 (certificate rest)

theorem SharedRows.pass (rows : SharedRows P) (v : rows.certificate.witness)
    (row : Σ T : List TensorTy, Certificate P T) (member : row ∈ rows) :
    IncludedAt v.val row.2.premise row.2.conclusion := by
  induction rows with
  | nil => simp at member
  | cons head rest ih =>
    let a := firstWitness (identityView P) (identityView P) head.2 (SharedRows.certificate rest) v
    let b := lastWitness (identityView P) (identityView P) head.2 (SharedRows.certificate rest) v
    rcases List.mem_cons.mp member with rfl | h
    · exact a.property
    · exact ih b h

end
end AlpogeBuckmaster.Translation.CellReduction

namespace AlpogeBuckmaster.Translation.ModeCoverNative
open NumericalCertificates RealNode ComplexNode InstanceData
open Breakdown.CertCell CoefficientEnclosure ModeCover ModeCoverLabels
open WeightEnclosure.Cumulative
open CellReduction (SharedRows)
open ModeCoverPieceReplay (amplitudeCertificate frequencyCertificate packedSources packedBounds LabelPasses)
noncomputable section

variable {s : Reduction.Layout n width c e m} {a : Sources s P} {cover : Layout e m}

/-- The packed label, length and coefficient tests use the same source and
table as the native charged-cover programs. -/
def ChecksLayout.coverLengthRow (L : ChecksLayout s a cover tableWidth) : Certificate P [R0] where
  premise := ⟨[[]], tensorMap [_w,ε] => yieldTensors [ε]⟩
  conclusion := coverLengthCheck s a.reduction L.tableData L.table.length

def coverLabelRow (s : Reduction.Layout n width c e m) (reps : Finset Label) (cover : Layout e m) :
    Certificate P [] :=
  ⟨⟨[], .ret .nil⟩, labelCheck s reps cover⟩

def coverRows (n : ℕ) (cover : Layout e m) : List (CoverRow n cover) :=
  let buckets : List cover.Bucket := Finset.univ.toList
  ((List.finRange n).flatMap fun K => buckets.map (CoverRow.cell K)) ++
    buckets.map CoverRow.far ++ buckets.map CoverRow.compact

theorem mem_coverRows (row : CoverRow n cover) : row ∈ coverRows n cover := by
  cases row <;> simp [coverRows, List.mem_map]

def ChecksLayout.resolvedRows (L : ChecksLayout s a cover tableWidth) : SharedRows P :=
  (List.finRange n).flatMap fun K =>
    (reductionCoverLabels s K).toList.flatMap fun ι =>
      [⟨_,coverResolvedCertificate s a.reduction L.tableData L.table K ι⟩,
       ⟨_,coverResolvedFloorCertificate s a.reduction L.tableData L.table K ι⟩]

def ChecksLayout.pieceRows (L : ChecksLayout s a cover tableWidth) (reps : Finset Label)
    (row : CoverRow n cover) (ι : Label) : SharedRows P :=
  let table := harmonicTable cover
  let x := packedSources s a.reduction table.label (harmonicCatalog s reps)
  let b := packedBounds L.tableData L.table.length (row.piece L.table)
  let ξ := labelHarmonic cover.azimuth ι
  let g := L.guard row
  let eps := (List.finRange e).flatMap fun i =>
    (if signedMember (cover.eps i) ξ then
      [⟨_,frequencyCertificate ξ x.period (x.epsFrame i) (b.epsFreq i)⟩] else []) ++
    ((List.finRange 4).flatMap fun j =>
      [⟨_,amplitudeCertificate g (x.amplitudes j) (b.epsInward i j) (table.inwardMargin (cover.eps i) ξ)⟩,
       ⟨_,amplitudeCertificate g (x.amplitudes j) (b.epsOutward i j) (table.outwardMargin (cover.eps i) ξ)⟩])
  let mu := (List.finRange m).flatMap fun i =>
    (if signedMember (cover.mu i) ξ then
      [⟨_,frequencyCertificate ξ x.period (x.muFrame i) (b.muFreq i)⟩] else []) ++
    ((List.finRange 4).flatMap fun j =>
      [⟨_,amplitudeCertificate g (x.amplitudes j) (b.muInward i j) (table.inwardMargin (cover.mu i) ξ)⟩,
       ⟨_,amplitudeCertificate g (x.amplitudes j) (b.muOutward i j) (table.outwardMargin (cover.mu i) ξ)⟩])
  eps ++ mu

def ChecksLayout.coverRows (L : ChecksLayout s a cover tableWidth) (reps : Finset Label) :
    SharedRows P :=
  ([⟨_,coverLabelRow s reps cover⟩, ⟨_,L.coverLengthRow⟩] ++ L.resolvedRows) ++
    (ModeCoverNative.coverRows n cover).flatMap fun row =>
      ⟨_,coverFloorCertificate s a.reduction L.tableData L.table
        (WeightEnclosure.LabelAlignment.classes s.weights.weights cover) row⟩ ::
      match cover.representative row.bucket with
      | some ι => L.pieceRows reps row ι
      | none => []

def ChecksLayout.coverCertificate (L : ChecksLayout s a cover tableWidth) (reps : Finset Label) :=
  (L.coverRows reps).certificate

private theorem ChecksLayout.resolved_mem (L : ChecksLayout s a cover tableWidth) (reps : Finset Label)
    (K : Fin n) (ι : Label) (h : ι ∈ reductionCoverLabels s K) :
    ⟨_,coverResolvedCertificate s a.reduction L.tableData L.table K ι⟩ ∈ L.coverRows reps ∧
    ⟨_,coverResolvedFloorCertificate s a.reduction L.tableData L.table K ι⟩ ∈ L.coverRows reps := by
  unfold ChecksLayout.coverRows
  constructor <;> apply List.mem_append_left
  all_goals
    apply List.mem_append_right
    apply List.mem_flatMap.mpr
    refine ⟨K,List.mem_finRange K,?_⟩
    exact List.mem_flatMap.mpr ⟨ι,Finset.mem_toList.mpr h,by simp⟩

theorem ChecksLayout.coverPass (L : ChecksLayout s a cover tableWidth) (reps : Finset Label)
    (v : (L.coverCertificate reps).witness) :
    CoverPass s a.reduction L.tableData L.table (WeightEnclosure.LabelAlignment.classes s.weights.weights cover)
      (reductionCoverLabels s) v.val := by
  constructor
  · intro row
    refine SharedRows.pass (L.coverRows reps) v
      ⟨_, coverFloorCertificate s a.reduction L.tableData L.table
        (WeightEnclosure.LabelAlignment.classes s.weights.weights cover) row⟩ ?_
    unfold ChecksLayout.coverRows
    apply List.mem_append_right
    exact List.mem_flatMap.mpr ⟨row,mem_coverRows row,by simp⟩
  · intro K ι h
    exact SharedRows.pass (L.coverRows reps) v _ (L.resolved_mem reps K ι h).1
  · intro K ι h
    exact SharedRows.pass (L.coverRows reps) v _ (L.resolved_mem reps K ι h).2

theorem ChecksLayout.labels_of_cover (L : ChecksLayout s a cover tableWidth) (reps : Finset Label)
    (v : (L.coverCertificate reps).witness) : (labelCheck s reps cover).Mem v.val (.nil : Tuple Tensor []) := by
  have hp := SharedRows.pass (L.coverRows reps) v ⟨_,coverLabelRow s reps cover⟩ (by simp [ChecksLayout.coverRows])
  exact hp .nil trivial

theorem ChecksLayout.length_of_cover (L : ChecksLayout s a cover tableWidth) (reps : Finset Label)
    (v : (L.coverCertificate reps).witness) (ε : ℝ) (hε : 0 < ε) :
    L.coverLengthRow.conclusion.Mem v.val (scalarArgs [ε]) := by
  have hp := SharedRows.pass (L.coverRows reps) v ⟨_,L.coverLengthRow⟩ (by simp [ChecksLayout.coverRows])
  exact hp (scalarArgs [ε]) ⟨fun _ => hε,trivial⟩

theorem ChecksLayout.piecePass (L : ChecksLayout s a cover tableWidth) (reps : Finset Label)
    (v : (L.coverCertificate reps).witness) (row : CoverRow n cover) (ι : Label)
    (representative : cover.representative row.bucket = some ι) :
    LabelPasses v.val cover ι (harmonicTable cover)
      (packedSources s a.reduction (harmonicTable cover).label (harmonicCatalog s reps))
      (packedBounds L.tableData L.table.length (row.piece L.table)) (L.guard row) := by
  have pass (test : Σ T : List TensorTy, Certificate P T) (member : test ∈ L.pieceRows reps row ι) :
      IncludedAt v.val test.2.premise test.2.conclusion := by
    apply SharedRows.pass (L.coverRows reps) v test
    unfold ChecksLayout.coverRows
    apply List.mem_append_right
    apply List.mem_flatMap.mpr
    refine ⟨row,mem_coverRows row,?_⟩
    exact List.mem_cons_of_mem _ (by simpa only [representative] using member)
  let t := harmonicTable cover
  let x := packedSources s a.reduction t.label (harmonicCatalog s reps)
  let b := packedBounds L.tableData L.table.length (row.piece L.table)
  let g := L.guard row
  let ξ := labelHarmonic cover.azimuth ι
  constructor
  · intro i hi
    refine pass ⟨_, frequencyCertificate ξ x.period (x.epsFrame i) (b.epsFreq i)⟩ ?_
    unfold ChecksLayout.pieceRows
    apply List.mem_append_left
    exact List.mem_flatMap.mpr ⟨i,List.mem_finRange i,by simp [hi, ξ, x, t, b]⟩
  · intro i hi
    refine pass ⟨_, frequencyCertificate ξ x.period (x.muFrame i) (b.muFreq i)⟩ ?_
    unfold ChecksLayout.pieceRows
    apply List.mem_append_right
    exact List.mem_flatMap.mpr ⟨i,List.mem_finRange i,by simp [hi, ξ, x, t, b]⟩
  · intro i j
    refine pass ⟨_, amplitudeCertificate g (x.amplitudes j) (b.epsInward i j) (t.inwardMargin (cover.eps i) ξ)⟩ ?_
    unfold ChecksLayout.pieceRows
    apply List.mem_append_left
    exact List.mem_flatMap.mpr ⟨i,List.mem_finRange i,
      List.mem_append_right _ (List.mem_flatMap.mpr ⟨j,List.mem_finRange j,by simp [ξ, x, t, b, g]⟩)⟩
  · intro i j
    refine pass ⟨_, amplitudeCertificate g (x.amplitudes j) (b.epsOutward i j) (t.outwardMargin (cover.eps i) ξ)⟩ ?_
    unfold ChecksLayout.pieceRows
    apply List.mem_append_left
    exact List.mem_flatMap.mpr ⟨i,List.mem_finRange i,
      List.mem_append_right _ (List.mem_flatMap.mpr ⟨j,List.mem_finRange j,by simp [ξ, x, t, b, g]⟩)⟩
  · intro i j
    refine pass ⟨_, amplitudeCertificate g (x.amplitudes j) (b.muInward i j) (t.inwardMargin (cover.mu i) ξ)⟩ ?_
    unfold ChecksLayout.pieceRows
    apply List.mem_append_right
    exact List.mem_flatMap.mpr ⟨i,List.mem_finRange i,
      List.mem_append_right _ (List.mem_flatMap.mpr ⟨j,List.mem_finRange j,by simp [ξ, x, t, b, g]⟩)⟩
  · intro i j
    refine pass ⟨_, amplitudeCertificate g (x.amplitudes j) (b.muOutward i j) (t.outwardMargin (cover.mu i) ξ)⟩ ?_
    unfold ChecksLayout.pieceRows
    apply List.mem_append_right
    exact List.mem_flatMap.mpr ⟨i,List.mem_finRange i,
      List.mem_append_right _ (List.mem_flatMap.mpr ⟨j,List.mem_finRange j,by simp [ξ, x, t, b, g]⟩)⟩

end
end AlpogeBuckmaster.Translation.ModeCoverNative
