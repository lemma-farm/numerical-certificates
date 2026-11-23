import Certificate.InstanceDataReductionView
import Translation.InstanceDataModelShared
import Translation.ReductionAdjoint
import Auxiliary.AdjointEnclosurePack

namespace AlpogeBuckmaster.Translation.InstanceData.ReductionView
open NumericalCertificates ComplexNode
open private flag flag_eq from Auxiliary.MemberData
open private gate selected from Auxiliary.AdjointEnclosurePack
open private dataMap from Certificate.AppendBlock
open private liftRefs inputRefs from NumericalCertificates.DSL
open private select_lift select_all one from Translation.AppendBlock
noncomputable section

def reductionData (s : ReductionAdjoint.Layout n) (ms : InstanceModel.Layout n) (w : Tensor (Data s ms width)) :
    Tensor (ReductionAdjoint.Data s) :=
  AppendBlock.baseData (appendedWidth s ms width) w

theorem reductionInput_eval (s : ReductionAdjoint.Layout n) (ms : InstanceModel.Layout n)
    (w : Tensor (Data s ms width)) :
    (reductionInput s ms width).eval (.cons w .nil) = .cons (reductionData s ms w) .nil :=
  one _


def modelLinkData (s : ReductionAdjoint.Layout n) (ms : InstanceModel.Layout n) (w : Tensor (Data s ms width)) :
    Tensor (ModelLink.Data (modelLayout s ms) width) :=
  ((modelLinkInput s ms width).eval (.cons w .nil)).get .here

theorem modelLinkArgs_eval (s : ReductionAdjoint.Layout n) (ms : InstanceModel.Layout n)
    (w : Tensor (Data s ms width)) (xs : Tuple Tensor (ReductionAdjoint.Tests s)) :
    (modelLinkArgs s ms width).eval (.cons w xs) = .cons (modelLinkData s ms w) xs := by
  simp only [modelLinkArgs, dataMap, TensorMap.pairMaps_eval, TensorMap.pipeMaps_eval]
  change ((modelLinkInput s ms width).eval (.cons w .nil)).append
    (selectTensors (.cons w xs) (liftRefs _ (inputRefs _))) = _
  rw [select_lift, select_all, one ((modelLinkInput s ms width).eval _)]
  rfl

def sourceIndex (s : ReductionAdjoint.Layout n) (i : ℕ) : ℕ :=
  if i < cellWidth s then i else if i < scaledEnd s then
    ReferenceInstantiation.width s.base.base + (i-cellWidth s)
  else reductionWidth s+(i-scaledEnd s)

private theorem reference_fits (s : ReductionAdjoint.Layout n) :
    ReductionCandidate.width s.base.base ≤ reductionWidth s := by
  let b := s.base.base
  change ReductionCandidate.width b ≤ ((ReductionCandidate.width b+ReductionCandidate.linksWidth b+
    s.base.extraWidth)+FrozenEnclosureCandidate.blockWidth b)+AdjointEnclosure.blockWidth (ReductionAdjoint.enclosure s)
  omega

private theorem cell_fits (s : ReductionAdjoint.Layout n) :
    cellWidth s ≤ ReferenceInstantiation.width s.base.base := by
  let b := s.base.base
  change AdjointCandidate.baseWidth b.base ≤
    (AdjointCandidate.baseWidth b.base+AdjointCandidate.adjointWidth b.base)+InstantiationCandidate.pressureWidth b
  omega

theorem sourceIndex_lt (s : ReductionAdjoint.Layout n) (ms : InstanceModel.Layout n)
    (i : Fin (ModelLink.Data (modelLayout s ms) width).shape.head!) :
    sourceIndex s i.val < (Data s ms width).shape.head! := by
  let c := cellWidth s
  let k := ReferenceInstantiation.scaledWidth s.base.base
  let r := ReferenceInstantiation.width s.base.base
  let p := reductionWidth s
  let m := appendedWidth s ms width
  have hi : i.val < c+k+m := by
    have h := i.isLt
    change i.val < c+k+ModelCandidate.modelWidth (modelLayout s ms)+width at h
    change i.val < c+k+(ModelCandidate.modelWidth (modelLayout s ms)+width)
    omega
  have hc : c ≤ r := cell_fits s
  have hr : r+k ≤ p := reference_fits s
  change (if i.val<c then i.val else if i.val<c+k then r+(i.val-c) else p+(i.val-(c+k))) < p+m
  split <;> first | omega | split <;> omega

/-- Every coordinate of the model link comes from a single in-bounds address
in the cumulative candidate. This includes complex weight and model entries. -/
theorem modelLinkData_entry (s : ReductionAdjoint.Layout n) (ms : InstanceModel.Layout n)
    (w : Tensor (Data s ms width)) (i : Fin (ModelLink.Data (modelLayout s ms) width).shape.head!) :
    modelLinkData s ms w (vecCoord i) = w (vecCoord ⟨sourceIndex s i.val, sourceIndex_lt s ms i⟩) := by
  let c := cellWidth s
  let e := scaledEnd s
  let r := ReferenceInstantiation.width s.base.base
  let p := reductionWidth s
  let total := (ModelLink.Data (modelLayout s ms) width).shape.head!
  have hi : i.val < total := i.isLt
  have hce : c ≤ e := Nat.le_add_right _ _
  have he : e ≤ total := by
    change e ≤ e+ModelCandidate.modelWidth (modelLayout s ms)+width
    omega
  change (∑ u : Coord [(Data s ms width).shape.head!], gate (u 0).val
    ((i.val : ℤ)+((flag i.val e total-flag i.val c total)*((r : ℤ)-c)+
      (1-flag i.val e total)*((p : ℤ)-e))) * w u) = _
  rw [flag_eq hi he, flag_eq hi (hce.trans he)]
  have address : (i.val : ℤ)+(((if i.val<e then 1 else 0)-(if i.val<c then 1 else 0))*((r : ℤ)-c)+
      (1-(if i.val<e then 1 else 0))*((p : ℤ)-e)) = (sourceIndex s i.val : ℤ) := by
    change _ = (((if i.val<c then i.val else if i.val<e then r+(i.val-c) else p+(i.val-e)) : ℕ) : ℤ)
    by_cases hc : i.val<c
    · simp [hc,hc.trans_le hce]
    · by_cases h : i.val<e
      · simp only [hc,h,ite_true,ite_false,sub_zero,one_mul,sub_self,zero_mul,add_zero,
          Nat.cast_add, Nat.cast_sub (Nat.le_of_not_lt hc)]
        ring
      · simp only [hc,h,ite_false,sub_self,zero_mul,sub_zero,one_mul,zero_add,
          Nat.cast_add, Nat.cast_sub (Nat.le_of_not_lt h)]
        ring
  rw [address]
  have read := selected (n := (Data s ms width).shape.head!) w 0
    ⟨sourceIndex s i.val, sourceIndex_lt s ms i⟩
  simp only [zero_add] at read
  exact read

def referenceData (s : ReductionAdjoint.Layout n) (ms : InstanceModel.Layout n) (w : Tensor (Data s ms width)) :
    Tensor (ReferenceInstantiation.Data s.base.base) :=
  ReductionCandidate.reference s.base.base (ReductionAdjoint.reductionData s (reductionData s ms w))

private theorem prefix_entry {a b : ℕ} (w : Tensor (AppendBlock.Data a b)) (i : ℕ) (hi : i < a) :
    AppendBlock.baseData b w (vecCoord ⟨i,hi⟩) =
      w (vecCoord ⟨i, hi.trans_le (Nat.le_add_right a b)⟩) :=
  AppendBlock.baseData_entry w ⟨i,hi⟩

theorem referenceData_entry (s : ReductionAdjoint.Layout n) (ms : InstanceModel.Layout n)
    (w : Tensor (Data s ms width)) (i : Fin (ReductionCandidate.width s.base.base)) :
    referenceData s ms w (vecCoord i) =
      w (vecCoord ⟨i.val, i.isLt.trans_le ((reference_fits s).trans (Nat.le_add_right _ _))⟩) := by
  let b := s.base.base
  let red := ReductionAdjoint.reductionData s (reductionData s ms w)
  let linked := FrozenEnclosureCandidate.potentialData s.base (ReductionAdjoint.baseData s (reductionData s ms w))
  let frozen := ReductionAdjoint.baseData s (reductionData s ms w)
  let root := reductionData s ms w
  have h1 : i.val < (ReductionCandidate.Data b).shape.head! := i.isLt.trans_le (Nat.le_add_right _ _)
  have h2 : i.val < (LinkedPotentials.Data s.base).shape.head! := h1.trans_le (Nat.le_add_right _ _)
  have h3 : i.val < (FrozenEnclosureCandidate.CandidateData s.base).shape.head! := h2.trans_le (Nat.le_add_right _ _)
  have h4 : i.val < reductionWidth s := h3.trans_le (Nat.le_add_right _ _)
  exact (prefix_entry (b := ReductionCandidate.linksWidth b) red _ i.isLt).trans
    ((prefix_entry (b := s.base.extraWidth) linked _ h1).trans
    ((prefix_entry (b := FrozenEnclosureCandidate.blockWidth b) frozen _ h2).trans
    ((prefix_entry (b := AdjointEnclosure.blockWidth (ReductionAdjoint.enclosure s)) root _ h3).trans
      (prefix_entry (b := appendedWidth s ms width) w _ h4))))

private theorem referenceCell_entry (b : InstantiationCandidate.Layout n) (v : Tensor (ReferenceInstantiation.Data b))
    (i : Fin (GivenCandidate.cellWidth (ReferenceInstantiation.rowLayout b))) :
    ReferenceInstantiation.cellData b v (vecCoord i) =
      v (vecCoord ⟨i.val, i.isLt.trans_le (by
        change AdjointCandidate.baseWidth b.base ≤
          (AdjointCandidate.baseWidth b.base+AdjointCandidate.adjointWidth b.base)+
            InstantiationCandidate.pressureWidth b+ReferenceInstantiation.scaledWidth b
        omega)⟩) := by
  let b0 := ReferenceInstantiation.baseData b v
  let b1 := InstantiationCandidate.baseData b b0
  have h1 : i.val < (AdjointCandidate.Data b.base).shape.head! := i.isLt.trans_le (Nat.le_add_right _ _)
  have h2 : i.val < ReferenceInstantiation.width b := h1.trans_le (Nat.le_add_right _ _)
  exact (prefix_entry (b := AdjointCandidate.adjointWidth b.base) b1 _ i.isLt).trans
    ((prefix_entry (b := InstantiationCandidate.pressureWidth b) b0 _ h1).trans
      (prefix_entry (b := ReferenceInstantiation.scaledWidth b) v _ h2))

private theorem prefixModel_entry (s : ModelCandidate.Layout n) (v : Tensor (ModelLink.Data s width))
    (i : Fin (ModelCandidate.baseWidth s)) :
    ModelCandidate.baseData s (ModelLink.modelData s v) (vecCoord i) =
      v (vecCoord ⟨i.val,i.isLt.trans_le ((Nat.le_add_right _ (ModelCandidate.modelWidth s)).trans
        (Nat.le_add_right _ width))⟩) :=
  (prefix_entry (b := ModelCandidate.modelWidth s) (ModelLink.modelData s v) _ i.isLt).trans
    (prefix_entry (b := width) v _ (i.isLt.trans_le (Nat.le_add_right _ _)))

private theorem same_entry (w : Tensor (CVec a)) {i j : Fin a} (eq : i.val = j.val) :
    w (vecCoord i) = w (vecCoord j) :=
  congrArg (fun k => w (vecCoord k)) (Fin.ext eq)

/-- Both certificates decode the original cell tensor, including its mesh,
parameters and affine frequency. -/
theorem cellData_eq (s : ReductionAdjoint.Layout n) (ms : InstanceModel.Layout n) (w : Tensor (Data s ms width)) :
    ModelCandidate.cellData (modelLayout s ms) (ModelLink.modelData (modelLayout s ms) (modelLinkData s ms w)) =
      ReferenceInstantiation.cellData s.base.base (referenceData s ms w) := by
  funext u
  let i : Fin (cellWidth s) := u 0
  have hu : u = vecCoord i := by funext a; exact Fin.cases rfl (fun j => Fin.elim0 j) a
  rw [hu]
  let b := s.base.base
  let m := modelLayout s ms
  let v := modelLinkData s ms w
  let j : Fin (ModelCandidate.baseWidth m) := ⟨i.val,i.isLt.trans_le (Nat.le_add_right _ _)⟩
  let k : Fin (ModelLink.Data m width).shape.head! :=
    ⟨i.val,j.isLt.trans_le ((Nat.le_add_right _ (ModelCandidate.modelWidth m)).trans (Nat.le_add_right _ width))⟩
  have ex : sourceIndex s (k.val) = i.val := ite_eq_left i.isLt
  have hl : ModelCandidate.cellData m (ModelLink.modelData m v) (vecCoord i) = _ :=
    (prefix_entry (b := GivenCandidate.scaledWidth m.base) (ModelCandidate.baseData m (ModelLink.modelData m v))
      i.val i.isLt).trans ((prefixModel_entry m v j).trans (modelLinkData_entry s ms w k))
  let ir : Fin (ReductionCandidate.width b) := ⟨i.val, i.isLt.trans_le
    ((cell_fits s).trans (Nat.le_add_right _ _))⟩
  exact hl.trans ((same_entry w ex).trans
    ((referenceCell_entry b (referenceData s ms w) i).trans (referenceData_entry s ms w ir)).symm)


theorem coupledCell_eq (s : ReductionAdjoint.Layout n) (ms : InstanceModel.Layout n)
    (w : Tensor (Data s ms width)) :
    coupledCell (modelLayout s ms).base (ModelLink.instanceData (modelLayout s ms) (modelLinkData s ms w)) =
      ReferenceInstantiation.cellData s.base.base (referenceData s ms w) :=
  (ModelLink.cellData_eq (modelLayout s ms) (modelLinkData s ms w)).symm.trans (cellData_eq s ms w)

/-- The scaled reference read by the model certificate is the original table
already checked by the reference instantiation. -/
theorem scaledData_eq (s : ReductionAdjoint.Layout n) (ms : InstanceModel.Layout n) (w : Tensor (Data s ms width)) :
    AppendBlock.blockData (cellWidth s)
      (ModelCandidate.baseData (modelLayout s ms) (ModelLink.modelData (modelLayout s ms) (modelLinkData s ms w))) =
      ReferenceInstantiation.scaledData s.base.base (referenceData s ms w) := by
  funext u
  let b := s.base.base
  let m := modelLayout s ms
  let v := modelLinkData s ms w
  let r := referenceData s ms w
  let i : Fin (ReferenceInstantiation.scaledWidth b) := u 0
  have hu : u = vecCoord i := by funext a; exact Fin.cases rfl (fun j => Fin.elim0 j) a
  rw [hu]
  let j : Fin (ModelCandidate.baseWidth m) := ⟨cellWidth s+i.val,Nat.add_lt_add_left i.isLt _⟩
  let k : Fin (ModelLink.Data m width).shape.head! :=
    ⟨j.val,j.isLt.trans_le ((Nat.le_add_right _ (ModelCandidate.modelWidth m)).trans (Nat.le_add_right _ width))⟩
  let ir : Fin (ReductionCandidate.width b) := ⟨ReferenceInstantiation.width b+i.val,Nat.add_lt_add_left i.isLt _⟩
  have address : sourceIndex s k.val = ir.val := by
    have h := i.isLt
    change (if cellWidth s+i.val < cellWidth s then _ else if cellWidth s+i.val < scaledEnd s then _ else _) = _
    have left : ¬ cellWidth s+i.val < cellWidth s := by omega
    have inside : cellWidth s+i.val < scaledEnd s := Nat.add_lt_add_left h _
    simp only [left,inside,ite_false,ite_true]
    change ReferenceInstantiation.width b+(cellWidth s+i.val-cellWidth s) = ReferenceInstantiation.width b+i.val
    omega
  have hl := (AppendBlock.blockData_entry (a := cellWidth s) (b := ReferenceInstantiation.scaledWidth b)
    (ModelCandidate.baseData m (ModelLink.modelData m v)) i).trans
    (congrArg Complex.re ((prefixModel_entry m v j).trans (modelLinkData_entry s ms w k)))
  have hr := (AppendBlock.blockData_entry (a := ReferenceInstantiation.width b)
    (b := ReferenceInstantiation.scaledWidth b) r i).trans
    (congrArg Complex.re (referenceData_entry s ms w ir))
  exact hl.trans ((congrArg Complex.re (same_entry w address)).trans hr.symm)

theorem modelData_entry (s : ReductionAdjoint.Layout n) (ms : InstanceModel.Layout n) (w : Tensor (Data s ms width))
    (i : Fin (ModelCandidate.modelWidth (modelLayout s ms))) :
    ModelCandidate.modelData (modelLayout s ms) (ModelLink.modelData (modelLayout s ms) (modelLinkData s ms w))
        (vecCoord i) =
      w (vecCoord ⟨reductionWidth s+i.val, by
        have h := i.isLt
        change reductionWidth s+i.val < reductionWidth s+(ModelCandidate.modelWidth (modelLayout s ms)+width)
        omega⟩) := by
  let m := modelLayout s ms
  let v := modelLinkData s ms w
  let j : Fin (ModelLink.modelWidth m) := ⟨scaledEnd s+i.val,Nat.add_lt_add_left i.isLt _⟩
  let k : Fin (ModelLink.Data m width).shape.head! := j.castLE (Nat.le_add_right _ _)
  have address : sourceIndex s k.val = reductionWidth s+i.val := by
    have h : cellWidth s ≤ scaledEnd s := Nat.le_add_right _ _
    have h1 : ¬ scaledEnd s+i.val < cellWidth s := by omega
    have h2 : ¬ scaledEnd s+i.val < scaledEnd s := by omega
    change (if scaledEnd s+i.val < cellWidth s then _ else if scaledEnd s+i.val < scaledEnd s then _ else _) = _
    rw [ite_eq_right h1,ite_eq_right h2]
    change reductionWidth s+(scaledEnd s+i.val-scaledEnd s) = reductionWidth s+i.val
    omega
  exact (ModelCandidate.modelData_entry m (ModelLink.modelData m v) i).trans
    ((prefix_entry (b := width) v j.val j.isLt).trans
      ((modelLinkData_entry s ms w k).trans (same_entry w address)))

private theorem weights_entry (m : ModelCandidate.Layout n) (w : Tensor (ModelLink.Data m width)) (i : Fin width) :
    coupledWeights m.base (ModelLink.instanceData m w) (vecCoord i) =
      w (vecCoord ⟨ModelLink.modelWidth m+i.val,Nat.add_lt_add_left i.isLt _⟩) := by
  let c := ModelLink.cellWidth m
  let p := ModelLink.modelWidth m
  let v := ModelLink.instanceData m w
  let j : Fin (c+width) := ⟨c+i.val,Nat.add_lt_add_left i.isLt c⟩
  have slice : coupledWeights m.base v (vecCoord i) = v (vecCoord j) := by
    change (∑ u : Coord [c+width], gate (u 0).val ((c : ℤ)+i.val)*v u) = _
    simpa only [zero_add,j,Nat.cast_add] using selected v 0 j
  refine slice.trans ?_
  let k : Fin (p+width) := ⟨p+i.val,Nat.add_lt_add_left i.isLt p⟩
  let cut := flag j.val c (c+width)
  change (∑ u : Coord [p+width], gate (u 0).val ((j.val : ℤ)+(1-cut)*((p : ℤ)-c))*w u) =
    w (vecCoord k)
  have tail : ¬ j.val < c := by change ¬ c+i.val<c; omega
  have hcut : cut = 0 :=
    (flag_eq j.isLt (Nat.le_add_right _ _)).trans (ite_eq_right tail)
  have addr : (j.val : ℤ)+(1-cut)*((p : ℤ)-c) = (k.val : ℤ) := by
    rw [hcut]
    change (((c+i.val : ℕ)) : ℤ) + (1-0)*((p : ℤ)-c) = (((p+i.val : ℕ)) : ℤ)
    push_cast
    ring
  rw [addr]
  simpa only [zero_add] using selected w 0 k

theorem weightData_entry (s : ReductionAdjoint.Layout n) (ms : InstanceModel.Layout n)
    (w : Tensor (Data s ms width)) (i : Fin width) :
    coupledWeights (modelLayout s ms).base (ModelLink.instanceData (modelLayout s ms) (modelLinkData s ms w))
        (vecCoord i) =
      w (vecCoord ⟨reductionWidth s+ModelCandidate.modelWidth (modelLayout s ms)+i.val, by
        have h := i.isLt
        change reductionWidth s+ModelCandidate.modelWidth (modelLayout s ms)+i.val <
          reductionWidth s+(ModelCandidate.modelWidth (modelLayout s ms)+width)
        omega⟩) := by
  let m := modelLayout s ms
  let v := modelLinkData s ms w
  let k : Fin (ModelLink.Data m width).shape.head! :=
    ⟨ModelLink.modelWidth m+i.val,Nat.add_lt_add_left i.isLt _⟩
  have address : sourceIndex s k.val = reductionWidth s+ModelCandidate.modelWidth m+i.val := by
    have h : cellWidth s ≤ scaledEnd s := Nat.le_add_right _ _
    let d := ModelCandidate.modelWidth m
    have h1 : ¬ (scaledEnd s+d)+i.val < cellWidth s := by omega
    have h2 : ¬ (scaledEnd s+d)+i.val < scaledEnd s := by omega
    change (if (scaledEnd s+d)+i.val < cellWidth s then _ else if (scaledEnd s+d)+i.val < scaledEnd s then _ else _) = _
    rw [ite_eq_right h1,ite_eq_right h2]
    change reductionWidth s+((scaledEnd s+d)+i.val-scaledEnd s) = reductionWidth s+d+i.val
    omega
  exact (weights_entry m v i).trans ((modelLinkData_entry s ms w k).trans (same_entry w address))

end
end AlpogeBuckmaster.Translation.InstanceData.ReductionView
