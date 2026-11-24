import Translation.CellReductionCoverCertificate
import Translation.InstanceDataReductionNativeCompanionsFarProgram
import Translation.InstanceDataReductionNativeCover
import Translation.ModeCoverNativeExterior

namespace AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
open NumericalCertificates RealNode
open CellReduction (SharedRows)
open ModeCoverNative
noncomputable section
attribute [local irreducible] Region.Mem

/-- A singleton bucket already resolved on a cell needs no off-mode test.
The two tail buckets are tested on every cell. -/
def offModeTested (s : Reduction.Layout n width c e m) (L : ModeCoverLabels.Layout e m)
    (K : Fin n) : L.Bucket → Bool
  | .inl ι => decide (ι.val ∉ ((rowLayout s).rowShift.rows.mesh.cells K).resolved)
  | .inr _ => true

variable (s : Reduction.Layout n width c e m) (a : Sources s P) (v : InputLayout s a)

def coverClasses :=
  WeightEnclosure.LabelAlignment.classes s.weights.weights v.cover.labels

private def dictionaryRow : Certificate P [] :=
  ⟨⟨[],.ret .nil⟩, ModeCoverCellCharges.dictionaryCheck a.cells.chargeKey v.cover.labels⟩

private def squareRow (b : v.cover.labels.Bucket) : Certificate P [] :=
  ⟨⟨[],.ret .nil⟩, (v.coverChecks s a).squareCheck b⟩

private def bucketRows (b : v.cover.labels.Bucket) : SharedRows P := [
  ⟨_,squareRow s a v b⟩, ⟨_,(v.coverChecks s a).geometryCertificate b⟩,
  ⟨_,(v.coverChecks s a).budgetCertificate b⟩,
  ⟨_,(v.coverChecks s a).rayCertificate (coverClasses s a v) b⟩,
  ⟨_,(v.coverChecks s a).compactCertificate (coverClasses s a v) b⟩]

private def offModeRows (K : Fin n) : SharedRows P :=
  (Finset.univ.toList.filter (offModeTested s v.cover.labels K)).map fun b =>
    ⟨_,(v.coverChecks s a).cellCertificate (coverClasses s a v) K b⟩

private def chargedRows : SharedRows P :=
  (⟨_,dictionaryRow s a v⟩ :: (List.finRange n).flatMap (offModeRows s a v)) ++
    Finset.univ.toList.flatMap (bucketRows s a v)

private def exteriorRows : SharedRows (ComplexNode.CVec a.exteriorWidth) := [
  ⟨_,ExteriorCoverData.stretchCertificate v.cover.charges⟩,
  ⟨_,ExteriorCoverData.penaltyCertificate v.cover.charges⟩,
  ⟨_,ExteriorCoverData.modeBoundCertificate a.exterior v.cover.charges⟩]

private def coverAndCharges :=
  CellReduction.join (CellReduction.identityView P) a.exteriorData
    (CellReduction.join (CellReduction.identityView P) (CellReduction.identityView P)
      ((v.coverChecks s a).coverCertificate v.reps) (chargedRows s a v).certificate)
    (exteriorRows s a v).certificate

/-- All cover, far-field, charge and reduction rows use the parent tensor
of the exact dependent tuple. -/
def withNativeCoverChecks (f : FarFieldView s a) :=
  CellReduction.join (CellReduction.identityView P) (CellReduction.identityView P)
    (withFarFieldChecks s a f) (coverAndCharges s a v)

def beforeNativeCoverChecks (f : FarFieldView s a) (w : (withNativeCoverChecks s a v f).witness) :
    (withFarFieldChecks s a f).witness :=
  CellReduction.firstWitness _ _ _ _ w

variable {f : FarFieldView s a} (w : (withNativeCoverChecks s a v f).witness)

private def coverAndChargesWitness : (coverAndCharges s a v).witness :=
  CellReduction.lastWitness _ _ _ _ w

private def coverWitness :
    (CellReduction.join (CellReduction.identityView P) (CellReduction.identityView P)
      ((v.coverChecks s a).coverCertificate v.reps) (chargedRows s a v).certificate).witness :=
  CellReduction.firstWitness _ _ _ _ (coverAndChargesWitness s a v w)

/-- The label, length, resolved and piece checks refer to the same tables as
the native charged-cover entries. -/
def nativeCoverWitness : ((v.coverChecks s a).coverCertificate v.reps).witness :=
  CellReduction.firstWitness _ _ _ _ (coverWitness s a v w)

private def chargedWitness : (chargedRows s a v).certificate.witness :=
  CellReduction.lastWitness _ _ _ _ (coverWitness s a v w)

include w in
theorem namedCharges_of_coverWitness :
    ∀ j, a.cells.chargeKey j ∈ v.cover.labels.exceptions := by
  have pass := (chargedRows s a v).pass (chargedWitness s a v w)
    ⟨_,dictionaryRow s a v⟩ (by simp [chargedRows])
  have premise : (dictionaryRow s a v).premise.Mem w.val .nil := by
    unfold Region.Mem
    trivial
  exact ModeCoverCellCharges.dictionary_of_mem a.cells.chargeKey v.cover.labels w.val .nil
    (pass .nil premise)

theorem offModePass_of_coverWitness (K : Fin n) (b : v.cover.labels.Bucket)
    (active : offModeTested s v.cover.labels K b = true) :
    ChargedCoverReplay.Passes ((v.coverChecks s a).cellCertificate (coverClasses s a v) K b) w.val := by
  let test : Σ T : List TensorTy, Certificate P T :=
    ⟨_,(v.coverChecks s a).cellCertificate (coverClasses s a v) K b⟩
  have checked : test ∈ chargedRows s a v := by
    unfold chargedRows
    apply List.mem_append_left
    apply List.mem_cons_of_mem
    apply List.mem_flatMap.mpr
    exact ⟨K,List.mem_finRange K,List.mem_map.mpr ⟨b,by simp [active],rfl⟩⟩
  exact (chargedRows s a v).pass (chargedWitness s a v w) test checked

private theorem bucketPass (b : v.cover.labels.Bucket) (r : Σ T : List TensorTy, Certificate P T)
    (hr : r ∈ bucketRows s a v b) : IncludedAt w.val r.2.premise r.2.conclusion :=
  (chargedRows s a v).pass (chargedWitness s a v w) r (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨b,by simp,hr⟩))

include w in
theorem square_of_coverWitness (b : v.cover.labels.Bucket)
    (square : (v.cover.tables.far b).shape = .square) :
    v.cover.labels.isAxial b = true := by
  have pass := bucketPass s a v w b ⟨_,squareRow s a v b⟩ (by simp [bucketRows])
  have premise : (squareRow s a v b).premise.Mem w.val .nil := by
    unfold Region.Mem
    trivial
  exact (v.coverChecks s a).square_of_mem b w.val .nil (pass .nil premise) square

set_option maxHeartbeats 750000 in
theorem exteriorPass_of_coverWitness :
    ExteriorPasses (v.coverChecks s a) w.val (coverClasses s a v) := by
  let z : (exteriorRows s a v).certificate.witness :=
    CellReduction.lastWitness (CellReduction.identityView P) a.exteriorData _ _
      (coverAndChargesWitness s a v w)
  refine ⟨fun b => ?_,fun b => ?_,fun b => ?_,fun b => ?_,?_⟩
  · exact bucketPass s a v w b ⟨_,(v.coverChecks s a).geometryCertificate b⟩ (by simp [bucketRows])
  · exact bucketPass s a v w b ⟨_,(v.coverChecks s a).budgetCertificate b⟩ (by simp [bucketRows])
  · exact bucketPass s a v w b ⟨_,(v.coverChecks s a).rayCertificate (coverClasses s a v) b⟩ (by simp [bucketRows])
  · exact bucketPass s a v w b ⟨_,(v.coverChecks s a).compactCertificate (coverClasses s a v) b⟩ (by simp [bucketRows])
  · have pass : ExteriorCoverData.ChargePasses a.exterior v.cover.charges z.val :=
      ⟨(exteriorRows s a v).pass z ⟨_,ExteriorCoverData.stretchCertificate v.cover.charges⟩ (by simp [exteriorRows]),
      (exteriorRows s a v).pass z ⟨_,ExteriorCoverData.penaltyCertificate v.cover.charges⟩ (by simp [exteriorRows]),
      (exteriorRows s a v).pass z ⟨_,ExteriorCoverData.modeBoundCertificate a.exterior v.cover.charges⟩
        (by simp [exteriorRows])⟩
    exact pass

end
end AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
