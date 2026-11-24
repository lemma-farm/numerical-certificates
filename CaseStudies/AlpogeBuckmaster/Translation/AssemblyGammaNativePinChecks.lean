import Translation.AssemblyGammaNativePin
import Translation.AssemblyGammaNativePinAffine
import Translation.PairSurrogatePinChecks
import Translation.InstanceDataReductionNativeInputs
import Translation.InstanceDataReductionEvalArgs

namespace AlpogeBuckmaster.Translation.AssemblyGamma
open NumericalCertificates RealNode
open Breakdown.CertCell Breakdown.CellCert.CellAnalysis
open CellCalculusRecord (FiniteLayout project projection_tuple)
open PotentialEntry (PinCellLayout read read_pipe)
open InstanceDataPins (Coefficients degreeAt coefficientView pad)
noncomputable section

variable {s : RowShift.Layout n} {P Q : TensorTy}

private def zeroCoefficients (d : ℕ) : TensorMap [P] [Coefficients d] :=
  tensorMap [_w] =>
    letTensor zero : Coefficients d := ∑ᵀ (i,j) over [] => 0;
    yieldTensors [zero]

private def pinReferenceMap (S : PinCellLayout Q n) (source : TensorMap [P] [Q])
    (K : Fin n) (ι : Label) (a b : Fin 3) (d : ℕ) : TensorMap [P] [Coefficients d] :=
  if ι ∈ S.labels K then source.pipeMaps (coefficientView S K ι a b d) else zeroCoefficients d

private theorem pinReferenceMap_poly (S : PinCellLayout Q n) (source : TensorMap [P] [Q])
    (K : Fin n) (ι : Label) (a b : Fin 3) (d : ℕ) (h : degreeAt S K ι a b ≤ d)
    (w : Tensor P) (box : CellBox) :
    let F := PotentialEntry.decodePinCells S (read source w)
    reference box (fun i j => read (pinReferenceMap S source K ι a b d) w (pairCoord i j)) =
      if ι ∈ F.labels K then reference box (F.comp K ι a b).coef else 0 := by
  intro F
  change _ = if ι ∈ S.labels K then _ else _
  by_cases active : ι ∈ S.labels K
  · rw [ite_eq_left active]
    simp only [pinReferenceMap, active, ite_true, read_pipe]
    by_cases stored : ι ∈ S.coefficientLabels K
    · let pol := S.polynomial K ⟨ι,stored⟩ a b
      have deg : pol.degree ≤ d := by simpa only [degreeAt, stored, dite_true] using h
      rw [PotentialEntry.pinCells_poly S (read source w) K ι stored a b]
      simp only [coefficientView, stored, dite_true, read_pipe]
      exact reference_pad box (read pol.data (read source w)) deg
    · rw [show (PotentialEntry.decodePinCells S (read source w)).comp K ι a b = CellPoly.zero by
        change (if h : ι ∈ S.coefficientLabels K then _ else CellPoly.zero) = CellPoly.zero
        rw [dite_eq_right stored]]
      simp only [coefficientView, stored, dite_false]
      change reference box (fun (_ _ : Fin (d+1)) => 0) = reference box CellPoly.zero.coef
      simp [reference, CellPoly.zero]
  · rw [ite_eq_right active]
    simp only [pinReferenceMap, active, ite_false]
    change reference box (fun (_ _ : Fin (d+1)) => 0) = 0
    simp [reference]

private def nativePinDegree (l : FiniteLayout P s k) (S : PinCellLayout Q n)
    (K : Fin n) (ι : Label) (a b : Fin 3) := max l.pairDegree (degreeAt S K ι a b)

private def packedPinColumn (l : FiniteLayout P s k) (K : Fin n) (ι : l.pairLabels)
    (i : Fin k) (a b : Fin 3) : TensorMap [P] [Coefficients l.pairDegree] :=
  (l.pairCoefficients K).pipeMaps
    (pinProfileCoefficients _ k _ (Fintype.equivFin l.pairLabels ι) i a b)

private theorem profileGather_poly {D : CellLayerData k C e m} (A : Profiles D d)
    (K : Fin D.mesh.count) (ι : A.labels) (i : Fin k) (a b : Fin 3) :
    physical (fun u v =>
      read (pinProfileCoefficients _ k d (Fintype.equivFin A.labels ι) i a b)
        (A.coefficients K) (pairCoord u v)) = A.poly K ι.val (.inr i) (a,b) := by
  unfold PotentialEntry.read Profiles.poly
  rw [pinProfileCoefficients_eval, dite_eq_left ι.property]
  rfl

private theorem packedPinColumn_poly (l : FiniteLayout P s k) (w : Tensor P)
    (D : CellLayerData k C e m) (same : l.toLayout.mesh w = D.mesh) (K : Fin D.mesh.count)
    (ι : l.pairLabels) (i : Fin k) (a b : Fin 3) :
    let K' : Fin n := K.cast (congrArg CellMesh.count same).symm
    physical (fun u v => read (packedPinColumn l K' ι i a b) w (pairCoord u v)) =
      (l.profiles w D same).poly K ι.val (.inr i) (a,b) := by
  intro K'
  unfold packedPinColumn
  rw [read_pipe]
  exact profileGather_poly (l.profiles w D same) K ι i a b

/-- Coefficient residual on the actual packed pin column and its source
reference polynomial. Both columns are extended to their common degree. -/
def pinBulkMap (l : FiniteLayout P s k) (S : PinCellLayout Q n) (source : TensorMap [P] [Q])
    (K : Fin n) (ι : l.pairLabels) (i : Fin k) (a b : Fin 3) :
    TensorMap [P] [Coefficients (nativePinDegree l S K ι.val a b)] :=
  let d := nativePinDegree l S K ι.val a b
  let pair := (packedPinColumn l K ι i a b).pipeMaps (pad l.pairDegree d)
  let raw := pinReferenceMap S source K ι.val a b d
  let pin := (raw.pairMaps (l.toLayout.endpoints K)).pipeMaps (referenceToPhysical d)
  (pair.pairMaps pin).pipeMaps (pinDifference d)

private theorem pinBulkMap_sound (l : FiniteLayout P s k) (S : PinCellLayout Q n)
    (source : TensorMap [P] [Q]) (w : Tensor P) (D : CellLayerData k C e m)
    (same : l.toLayout.mesh w = D.mesh) (K : Fin D.mesh.count)
    (ι : l.pairLabels) (i : Fin k) (a b : Fin 3)
    (check : TreeGauge.EntriesVanish
      (read (pinBulkMap l S source (K.cast (congrArg CellMesh.count same).symm) ι i a b) w)) :
    let K' : Fin n := K.cast (congrArg CellMesh.count same).symm
    let F := PotentialEntry.decodePinCells S (read source w)
    (l.profiles w D same).poly K ι.val (.inr i) (a,b) =
      if ι.val ∈ F.labels K' then reference (D.mesh.box K) (F.comp K' ι.val a b).coef else 0 := by
  intro K' F
  let d := nativePinDegree l S K' ι.val a b
  let L := read (packedPinColumn l K' ι i a b) w
  let R := read (pinReferenceMap S source K' ι.val a b d) w
  let box := D.mesh.box K
  have transport {M N : CellMesh} (equal : M = N) (J : Fin N.count) :
      M.box (J.cast (congrArg CellMesh.count equal).symm) = N.box J := by
    subst M
    rfl
  have sameBox : (l.toLayout.mesh w).box K' = box := transport same K
  have endpts := l.toLayout.endpoints_eq w K'
  rw [sameBox] at endpts
  dsimp only at endpts
  have lp : l.pairDegree ≤ d := le_max_left _ _
  have rp : degreeAt S K' ι.val a b ≤ d := le_max_right _ _
  have eq (u v : Fin (d+1)) : read (pad l.pairDegree d) L (pairCoord u v) =
      referencePhysicalCoefficients box R (pairCoord u v) := by
    have h := check.at u v
    change (PotentialEntry.read (pinBulkMap l S source K' ι i a b) w) (pairCoord u v) = 0 at h
    unfold pinBulkMap PotentialEntry.read at h
    rw [TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval, TensorMap.pipeMaps_eval,
      TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval, projection_tuple,
      projection_tuple (pinReferenceMap S source K' ι.val a b d) w, endpts] at h
    change (((pinDifference d).eval ((.cons (read (pad l.pairDegree d) L) .nil : Tuple Tensor [Coefficients d]).append
      ((referenceToPhysical d).eval (.cons R (.cons (fun _ => box.r₁) (.cons (fun _ => box.r₂)
        (.cons (fun _ => box.z₁) (.cons (fun _ => box.z₂) .nil)))))))).get .here (pairCoord u v)) = 0 at h
    rw [referenceToPhysical_eval, show
      (.cons (read (pad l.pairDegree d) L) .nil : Tuple Tensor [Coefficients d]).append
        (.cons (referencePhysicalCoefficients box R) .nil) =
      .cons (read (pad l.pairDegree d) L) (.cons (referencePhysicalCoefficients box R) .nil) from rfl,
      pinDifference_eval] at h
    exact sub_eq_zero.mp h
  have polys := congrArg (physical (d := d)) (funext fun u => funext fun v => eq u v)
  rw [physical_pad L lp, referencePhysicalCoefficients_poly, packedPinColumn_poly l w D same K ι i a b,
    pinReferenceMap_poly S source K' ι.val a b d rp w box] at polys
  exact polys

theorem pinBulk_of_maps (l : FiniteLayout P s k) (S : Fin k → PinCellLayout Q n)
    (source : TensorMap [P] [Q]) (w : Tensor P) (D : CellLayerData k C e m)
    (same : l.toLayout.mesh w = D.mesh)
    (actual : HEq D.pinValues (fun i => PotentialEntry.decodePinCells (S i) (read source w)))
    (check : ∀ K i (ι : l.pairLabels) a b,
      TreeGauge.EntriesVanish (read (pinBulkMap l (S i) source K ι i a b) w)) :
    PairSurrogate.PinBulkChecks (l.profiles w D same) := by
  have transport {m n : ℕ} (e : m = n) (F : Fin k → CellMatField n)
      (G : Fin k → CellMatField m) (same : HEq F G) (K : Fin n) (i : Fin k) :
      (F i).labels K = (G i).labels (K.cast e.symm) ∧
        (F i).comp K = (G i).comp (K.cast e.symm) := by
    subst n
    cases eq_of_heq same
    exact ⟨rfl,rfl⟩
  intro K i ι hi a b
  dsimp only
  intro x _
  let count : n = D.mesh.count := congrArg CellMesh.count same
  let K' : Fin n := K.cast count.symm
  let F := PotentialEntry.decodePinCells (S i) (read source w)
  have pol : (l.profiles w D same).poly K ι (.inr i) (a,b) =
      if ι ∈ F.labels K' then reference (D.mesh.box K) (F.comp K' ι a b).coef else 0 :=
    pinBulkMap_sound l (S i) source w D same K ⟨ι,hi⟩ i a b (check K' i ⟨ι,hi⟩ a b)
  have carried : (D.pinValues i).labels K = F.labels K' ∧
      (D.pinValues i).comp K = F.comp K' := transport count _ _ actual K i
  rw [← carried.1, ← carried.2] at pol
  exact congrArg (fun p : Poly => p.coeff x) pol

end
end AlpogeBuckmaster.Translation.AssemblyGamma

namespace AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
open NumericalCertificates AssemblyGamma
open Breakdown.CertCell
open PotentialEntry (read read_pipe)
open private potentialInput_read from Translation.InstanceDataReductionEvalArgs
open private partial_geometry carried_pins from Translation.LinkedPotentials
open private withQuad from Translation.ReductionAdjoint
noncomputable section

def pinSource (s : Reduction.Layout n width c e m) (a : Sources s P) :
    TensorMap [P] [LinkedPotentials.Data s.base.base] :=
  a.reduction.pipeMaps (Reduction.potentialInput s)

private theorem pinSource_read (s : Reduction.Layout n width c e m) (a : Sources s P) (w : Tensor P) :
    read (pinSource s a) w = Reduction.potentialData s (a.data w) := by
  unfold pinSource
  rw [read_pipe, potentialInput_read]
  rfl

private theorem pinValues_actual (s : Reduction.Layout n width c e m) (a : Sources s P)
    (v : InputLayout s a) (w : Tensor P) :
    HEq (v.inputs s a w).D.pinValues (fun i =>
      PotentialEntry.decodePinCells ((LinkedPotentials.potentialLayout s.base.base).pinCells i)
        (read (pinSource s a) w)) := by
  rw [pinSource_read]
  let u := a.data w
  let B := entries s a v.shells v.offset w
  let model := decodedData s a w v.reps B.offset
  let count := mesh_count s a w v.reps B.offset
  let base := Reduction.root s u
  let A := Reduction.ambient s u model count
  let C := FrozenEnclosureCandidate.withModel s.base.base.base
    (FrozenEnclosureCandidate.shiftTable s.base.base (ReductionAdjoint.baseData s.base base))
    (ReductionAdjoint.ambientData s.base base A)
  let E := FrozenEnclosureCandidate.withModelNumbers s.base.base
    (ReductionAdjoint.baseData s.base base) (withQuad s.base base B)
  let p := Reduction.potentialData s u
  change HEq (LinkedPotentials.decodedData s.base.base p v.reps C count E).pinValues
    (LinkedPotentials.potentials s.base.base p).pins.pinCells
  let H := LinkedPotentials.pinAmbient s.base.base p C count
  let j := LinkedPotentials.baseData s.base.base p
  let values := (partial_geometry s.base.base.base j v.reps H count E).2.2.1
  exact values.trans (heq_of_eq (carried_pins count _))

def InputLayout.pinBulkChecks (s : Reduction.Layout n width c e m) (a : Sources s P)
    (_v : InputLayout s a) (w : Tensor P) : Prop :=
  let l := a.cells.forReduction s a.reduction
  let p := (LinkedPotentials.potentialLayout s.base.base).pinCells
  ∀ K i (ι : l.pairLabels) (u v : Fin 3),
    TreeGauge.EntriesVanish (PotentialEntry.read (pinBulkMap l (p i) (pinSource s a) K ι i u v) w)

/-- The packed coefficient tests prove the bulk check for the pin values
installed in the native dependent input. -/
theorem InputLayout.pinBulk_of_checks (s : Reduction.Layout n width c e m) (a : Sources s P)
    (v : InputLayout s a) (w : Tensor P) (checks : v.pinBulkChecks s a w) :
    PairSurrogate.PinBulkChecks ((a.cells.forReduction s a.reduction).profiles w (v.inputs s a w).D
      (cellMesh s a w v.reps (entries s a v.shells v.offset w))) :=
  pinBulk_of_maps _ _ _ w _ _ (pinValues_actual s a v w) checks

end
end AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
