import Certificate.InstanceDataModelLink
import Translation.InstanceDataModelCandidate
import Translation.InstanceDataCoupling
import Auxiliary.MemberData

namespace AlpogeBuckmaster.Translation.InstanceData.ModelLink
open NumericalCertificates ComplexNode
open private dataMap pull from Certificate.AppendBlock
open private baseArgs_eval pull_mem select_lift select_all one from Translation.AppendBlock
open private liftRefs inputRefs from NumericalCertificates.DSL
open private flag_eq from Auxiliary.MemberData
noncomputable section

def modelData (s : ModelCandidate.Layout n) (w : Tensor (Data s width)) :
    Tensor (ModelCandidate.Data s) := AppendBlock.baseData width w

def instanceData (s : ModelCandidate.Layout n) (w : Tensor (Data s width)) :
    Tensor (CoupledData s.base width) := ((instanceInput s width).eval (.cons w .nil)).get .here

private theorem instancePrefix_entry (s : ModelCandidate.Layout n) (w : Tensor (Data s width))
    (i : Fin (cellWidth s)) :
    instanceData s w (vecCoord (i.castLE (Nat.le_add_right _ _))) =
      w (vecCoord ⟨i.val, by
        change i.val < (GivenCandidate.cellWidth s.base+GivenCandidate.scaledWidth s.base)+
          ModelCandidate.modelWidth s+width
        have hi : i.val < GivenCandidate.cellWidth s.base := i.isLt
        omega⟩) := by
  let k := cellWidth s
  let l := modelWidth s
  have hi : i.val < k := i.isLt
  have bound : i.val < l+width := by
    change i.val < (k+GivenCandidate.scaledWidth s.base)+ModelCandidate.modelWidth s+width
    omega
  let j : Fin (l+width) := ⟨i.val,bound⟩
  let cut : ℤ := if ((i.val : ℤ)+(k+width)-k)/(k+width)=0 then 1 else 0
  change (∑ u : Coord [l+width],
    (((if ((u 0).val : ℤ)-(i.val+(1-cut)*((l : ℤ)-k))=0 then 1 else 0 : ℤ) : ℝ) : ℂ) * w u) =
      w (vecCoord j)
  have hc : cut = 1 := by
    have hh := flag_eq (n := k+width) (i := i.val) (cut := k) (by omega) (by omega)
    exact hh.trans (ite_eq_left hi)
  rw [hc, sumVector]
  simp only [sub_self,zero_mul,add_zero]
  change (∑ a : Fin (l+width), (((if (a.val : ℤ)-i.val=0 then 1 else 0 : ℤ) : ℝ) : ℂ) *
    w (vecCoord a)) = w (vecCoord j)
  rw [Finset.sum_eq_single j]
  · simp [j]
  · intro a _ hn
    have ne : (a.val : ℤ) - i.val ≠ 0 := by
      intro e
      exact hn (Fin.ext (by change a.val=i.val; omega))
    simp [ne]
  · simp

/-- The shared layout stores one copy of the cell. Both certificates read
that tensor coordinate by coordinate. -/
theorem cellData_eq (s : ModelCandidate.Layout n) (w : Tensor (Data s width)) :
    ModelCandidate.cellData s (modelData s w) = coupledCell s.base (instanceData s w) := by
  funext u
  let i : Fin (cellWidth s) := u 0
  have hu : u = vecCoord i := by
    funext a
    exact Fin.cases rfl (fun j => Fin.elim0 j) a
  rw [hu]
  change AppendBlock.baseData (GivenCandidate.scaledWidth s.base)
      (AppendBlock.baseData (ModelCandidate.modelWidth s) (AppendBlock.baseData width w)) (vecCoord i) =
    AppendBlock.baseData width (instanceData s w) (vecCoord i)
  let j := i.castLE (Nat.le_add_right (cellWidth s) (GivenCandidate.scaledWidth s.base))
  let k := j.castLE (Nat.le_add_right (ModelCandidate.baseWidth s) (ModelCandidate.modelWidth s))
  have left := (AppendBlock.baseData_entry (a := cellWidth s) (b := GivenCandidate.scaledWidth s.base)
    (AppendBlock.baseData (ModelCandidate.modelWidth s) (AppendBlock.baseData width w)) i).trans
    ((AppendBlock.baseData_entry (a := ModelCandidate.baseWidth s) (b := ModelCandidate.modelWidth s)
      (AppendBlock.baseData width w) j).trans
      (AppendBlock.baseData_entry (a := modelWidth s) (b := width) w k))
  have right := (AppendBlock.baseData_entry (a := cellWidth s) (b := width) (instanceData s w) i).trans
    (instancePrefix_entry s w i)
  exact left.trans right.symm

private theorem instanceArgs_eval (s : ModelCandidate.Layout n) (w : Tensor (Data s width))
    (xs : Tuple Tensor (ModelCandidate.Tests s)) :
    (instanceArgs s width).eval (.cons w xs) = .cons (instanceData s w) xs := by
  simp only [instanceArgs,dataMap,TensorMap.pairMaps_eval,TensorMap.pipeMaps_eval]
  change ((instanceInput s width).eval (.cons w .nil)).append
    (selectTensors (.cons w xs) (liftRefs _ (inputRefs _))) = _
  rw [select_lift,select_all]
  rw [one ((instanceInput s width).eval (.cons w .nil))]
  rfl

attribute [local irreducible] Region.Mem

variable (s : ModelCandidate.Layout n)
  (t : WeightTableLayout width c s.base.rowShift.shift.chart.parameters nE nM)
  (forms : WeightEnclosure.ShapeLayout t.weights)
  (m : ModeLayout s.base.rowShift.shift.chart.parameters nE nM)
  (pins : InstanceDataPins.Layout (ShapeCandidate.Data s.base) s.base.rowShift.shift.chart.parameters n)

/-- The common model premise is precisely positive slack after prefix selection. -/
theorem slack_of_premise (w : Tensor (Data s width)) (xs : Tuple Tensor (ModelCandidate.Tests s))
    (hp : (certificate s t forms m pins).premise.Mem w xs) :
    ∀ u, 0 < xs.get .here u := by
  let r := modelData s w
  let g := ModelCandidate.baseData s r
  have a := baseArgs_eval (a := modelWidth s) (b := width) w xs
  have b := baseArgs_eval (a := ModelCandidate.baseWidth s) (b := ModelCandidate.modelWidth s) r xs
  have c := baseArgs_eval (a := cellWidth s) (b := GivenCandidate.scaledWidth s.base) g xs
  have h₁ := (pull_mem _ (ModelCandidate.certificate s).premise _ _ _ _ a).mp hp
  have h₂ := (pull_mem _ (GivenCandidate.certificate s.base).premise _ _ _ _ b).mp h₁
  have h₃ := (pull_mem _ (CellConstants.certificate s.base).premise _ _ _ _ c).mp h₂
  cases xs with | cons ε tail =>
  unfold CellConstants.certificate ShapeCandidate.certificate Region.Mem at h₃
  change (∀ u, 0 < ε u) ∧ True at h₃
  exact h₃.1

set_option maxHeartbeats 600000 in
def modelWitness (w : (certificate s t forms m pins).witness) :
    (ModelCandidate.certificate s).witness :=
  ⟨modelData s w.val,fun xs h => by
    have args := baseArgs_eval (a := modelWidth s) (b := width) w.val xs
    have pass := w.property xs ((pull_mem _ (ModelCandidate.certificate s).premise _ _ _ _ args).mpr h)
    simp only [certificate,Region.inter_mem] at pass
    exact (pull_mem _ _ _ _ _ _ args).mp pass.1⟩

set_option maxHeartbeats 600000 in
def instanceWitness (w : (certificate s t forms m pins).witness) :
    (fullCertificate s.base t forms m pins).witness :=
  ⟨instanceData s w.val,fun xs h => by
    have args := instanceArgs_eval s w.val xs
    have projection := baseArgs_eval (a := modelWidth s) (b := width) w.val xs
    have cellArgs := baseArgs_eval (a := cellWidth s) (b := width) (instanceData s w.val) xs
    have hcell : (CellConstants.certificate s.base).premise.Mem
        (coupledCell s.base (instanceData s w.val)) xs :=
      (pull_mem _ (CellConstants.certificate s.base).premise _ _ _ _ cellArgs).mp h
    rw [← cellData_eq] at hcell
    let v := modelData s w.val
    let base := ModelCandidate.baseData s v
    have givenArgs := baseArgs_eval (a := cellWidth s) (b := GivenCandidate.scaledWidth s.base) base xs
    have hgiven : (GivenCandidate.certificate s.base).premise.Mem base xs :=
      (pull_mem _ (CellConstants.certificate s.base).premise _ _ _ _ givenArgs).mpr hcell
    have modelArgs := baseArgs_eval (a := ModelCandidate.baseWidth s) (b := ModelCandidate.modelWidth s) v xs
    have hmodel : (ModelCandidate.certificate s).premise.Mem v xs :=
      (pull_mem _ (GivenCandidate.certificate s.base).premise _ _ _ _ modelArgs).mpr hgiven
    have pass := w.property xs ((pull_mem _ _ _ _ _ _ projection).mpr hmodel)
    simp only [certificate,Region.inter_mem] at pass
    exact (pull_mem _ _ _ _ _ _ args).mp pass.2⟩

end
end AlpogeBuckmaster.Translation.InstanceData.ModelLink
