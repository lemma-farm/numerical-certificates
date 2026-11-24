import Translation.AssemblyPotentialNativeCoverMask
import Translation.AssemblyPotentialNativeCharges
import Translation.AssemblyGammaNativeRangeRowAlignment
import Translation.TreeRowNativeDatumData
import Translation.CellReductionNativePivot
import Translation.AssemblyGammaNativeTensor

namespace AlpogeBuckmaster.Translation.AssemblyPotential.Packed
open NumericalCertificates RealNode ComplexNode Breakdown.CertCell CellCalculus Assembly
open AssemblyCellBlocks AssemblyCellBlocks.Packed CellCalculusRecord
open Breakdown.CellCert.CellFormula (CellDatum CellLayout)
open AssemblyGamma.NativeCertificate (vanish_sound)
open AssemblyGamma.NativeTensor (entry)
open private skeletonRow from Translation.CellCalculusRecordCore
open AssemblyGamma (nativePaperRow_eq)
open private nativePaperRow_read from Translation.AssemblyGammaNativeRangeLink
open private layout_eq from Translation.TreeRowNative
open private metadata_eq from Translation.CellReductionNativePivot
open private projectionMode projectionMask projectionMatrix offProjection
  from Translation.AssemblyPotentialNativeCoverMask
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 550000
set_option maxRecDepth 2500
set_option allowUnsafeReducibility true in
attribute [local reducible] CellCalculusRecord.Layout.mesh CellCalculusLayout.mesh
  CellMesh.decodeMesh FiniteLayout.withCharges

variable {shift : RowShift.Layout n} {p : CellPlan n} (l : FiniteLayout P shift k)
    (v : p.Inputs P l.rowCount k)

variable (w : Tensor P) (D : CellLayerData k C e m) (same : l.toLayout.mesh w = D.mesh)
local notation "Q" => l.withCharges w D same
local notation "R₀" => l.decodeWithPins w D same
local notation "L" => v.couplingLayout l w D same
local notation "A" => AssemblyCouplingPacked.decode L w

private def modeDatum (layout : CellLayout) (label : ℤ × ℤ) (d : layout.Datum) :
    Option (ℤ × ℤ) :=
  if isPressureDatum layout d then none else some label

private def pressureTag {modes : Finset ℤ} {vol side segs pres corners : ℕ}
    (datum : CellDatum modes vol side segs pres corners) : Bool :=
  match datum with
  | .inr (.inr (.inr (.inr (.inl _)))) => true
  | _ => false

private theorem pressureTag_eq (layout : CellLayout) (datum : layout.Datum) :
    isPressureDatum layout datum = pressureTag datum := by
  rcases datum with d | d | d | d | d | d | d | d <;> simp [isPressureDatum, pressureTag]

private theorem modeDatum_metadata (layout : CellLayout) (label : ℤ × ℤ) (datum : layout.Datum) :
    modeDatum (CellReductionPivot.metadata layout) label datum = modeDatum layout label datum := by
  simp only [modeDatum, pressureTag_eq, CellReductionPivot.metadata]

private def paperMode (K : Fin D.mesh.count) (a : CellVars Q R₀ K) : Option (ℤ × ℤ) :=
  a.elim (fun x => x.elim
    (fun d => modeDatum ((R₀).layouts K |>.layout d.1.val) d.1.val d.2)
    (fun _ => none)) (fun _ => none)

set_option maxHeartbeats 1000000 in
private theorem paperMode_eq (K : Fin D.mesh.count) (a : CellVars Q R₀ K) :
    let J : Fin n := K.cast (congrArg CellMesh.count same).symm
    projectionMode l J ((l.cellRow J).symm (l.paperRow w D same K a)) = paperMode l w D same K a := by
  dsimp only
  rw [← nativePaperRow_eq (l := l) w D same K]
  unfold projectionMode
  erw [nativePaperRow_read (l := l) w D same K a]
  rcases a with ((a | port) | weight)
  · let J := TreeRowNative.nativeCell l w D same K
    let b := TreeRowNative.datumEquiv l w D same K a
    let L₁ := ((R₀).layouts K).layout a.1.val
    let U := CellCalculusLayout.layout shift (skeletonRow shift) J b.1.val
    let shape := CellReductionPivot.metadata
    have label : b.1.val = a.1.val := TreeRowNative.datum_label l w D same K a
    have geometry : shape L₁ = shape U := calc
      _ = shape (CellCalculusLayout.layout shift (l.toLayout.rowData w) J a.1.val) :=
        congrArg shape (layout_eq l w D same K a.1.val)
      _ = shape (CellCalculusLayout.layout shift (l.toLayout.rowData w) J b.1.val) :=
        congrArg (fun q => shape (CellCalculusLayout.layout shift (l.toLayout.rowData w) J q)) label.symm
      _ = _ := metadata_eq shift (l.toLayout.rowData w) (skeletonRow shift) J b.1
    have datum : cast (congrArg CellLayout.Datum geometry) a.2 = b.2 :=
      eq_of_heq ((cast_heq _ a.2).trans (TreeRowNative.datum_data_heq l w D same K a).symm)
    have modeCast (S T : CellLayout) (h : S = T) (x : S.Datum) :
        modeDatum T a.1.val (cast (congrArg CellLayout.Datum h) x) = modeDatum S a.1.val x := by
      subst T
      rfl
    change modeDatum U b.1.val b.2 = modeDatum L₁ a.1.val a.2
    calc
      _ = modeDatum (shape U) b.1.val b.2 := (modeDatum_metadata U b.1.val b.2).symm
      _ = modeDatum (shape U) a.1.val b.2 :=
        congrArg (fun key => modeDatum (shape U) key b.2) label
      _ = modeDatum (shape U) a.1.val (cast (congrArg CellLayout.Datum geometry) a.2) :=
        congrArg (modeDatum (shape U) a.1.val) datum.symm
      _ = modeDatum (shape L₁) a.1.val a.2 := modeCast _ _ geometry a.2
      _ = _ := modeDatum_metadata L₁ a.1.val a.2
  · rfl
  · rfl

private theorem mask_sound (K : Fin D.mesh.count) (i j : CellVars Q R₀ K) :
    let J : Fin n := K.cast (congrArg CellMesh.count same).symm
    projectionMask l J (l.paperRow w D same K i) (l.paperRow w D same K j) = true →
    projectedPair (R := R₀) K i j := by
  intro J checked
  obtain ⟨he,hs⟩ := Bool.and_eq_true_iff.mp checked
  have eq := of_decide_eq_true he
  rw [paperMode_eq l w D same, paperMode_eq l w D same] at eq
  rw [paperMode_eq l w D same] at hs
  have ht : (paperMode l w D same K j).isSome = true := eq ▸ hs
  rcases i with ((a | _) | _) <;> rcases j with ((b | _) | _)
  all_goals simp [paperMode, modeDatum] at hs
  all_goals simp [paperMode, modeDatum] at ht
  have h₁ : isPressureDatum ((R₀).layouts K |>.layout a.1.val) a.2 = false := by
    apply Bool.eq_false_of_not_eq_true
    intro hp
    simp [hp] at hs
  have h₂ : isPressureDatum ((R₀).layouts K |>.layout b.1.val) b.2 = false := by
    apply Bool.eq_false_of_not_eq_true
    intro hp
    simp [hp] at ht
  have h : a.1.val = b.1.val := by simpa [paperMode,modeDatum,h₁,h₂] using eq
  exact ⟨a,b,rfl,rfl,Subtype.ext h,h₁,h₂⟩

open Classical in
theorem coverProjection_sound (K : Fin D.mesh.count)
    (test : let J : Fin n := K.cast (congrArg CellMesh.count same).symm
      AssemblyGamma.NativeCertificate.Tested (coverProjectionRegion l v J) w) :
    AssemblyRows.WeakMargins (fun ij : CellVars Q R₀ K × CellVars Q R₀ K =>
      if projectedPair (R := R₀) K ij.1 ij.2 then 0 else
        -‖((A).potential K).bandProjection ij.1 ij.2‖ ^ 2) := by
  classical
  let J : Fin n := K.cast (congrArg CellMesh.count same).symm
  have checked := vanish_sound (width := 0) (offProjection l v J) w test
  apply weakMargins_of_nonneg
  intro ij
  by_cases h : projectedPair (R := R₀) K ij.1 ij.2
  · simp [h]
  · let i := l.paperRow w D same K ij.1
    let j := l.paperRow w D same K ij.2
    have hm : projectionMask l J i j = false := by
      exact Bool.eq_false_of_not_eq_true (fun he => h (mask_sound l w D same K ij.1 ij.2 he))
    have zero := checked.at i j
    rw [offProjection, AssemblyGamma.NativeTensor.tabulate_eval] at zero
    change AssemblyRows.rowComplexAt
      (if projectionMask l J i j then AssemblyGamma.NativeTensor.zero
        else entry (projectionMatrix l v J) (pairCoord i j)) w = 0 at zero
    rw [ite_eq_right (by rw [hm]; decide), AssemblyGamma.NativeTensor.entry_eval] at zero
    have eq : ((A).potential K).bandProjection ij.1 ij.2 = 0 := by
      rw [projectionMatrix, TreeCandidate.Program.read_pipeMaps] at zero
      exact zero
    simp [h, eq]

end
end AlpogeBuckmaster.Translation.AssemblyPotential.Packed
