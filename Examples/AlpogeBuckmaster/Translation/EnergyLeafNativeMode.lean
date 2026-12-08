import Translation.EnergyLeafNativeFaceReplay
import Translation.EnergyLeafMomentMaps

namespace AlpogeBuckmaster.Translation.EnergyLeaf

open NumericalCertificates RealNode ComplexNode CellPolynomials Polynomial Matrix
open Breakdown.CertCell Breakdown.CertCell.CellCalculus Breakdown.CellCert.CellAnalysis
open Breakdown.CellCert.CellEnergy Breakdown.CellCert.CellFormula
open CellCalculusRecord
open TensorMap (pipeMaps_eval)
open Classical
open private nativeBases modeFace selectedFloor selectedFloor_eval from Translation.EnergyLeafNativeOperands
open private faceDatum modeFace_eval from Translation.EnergyLeafNativeFaceReplay
noncomputable section

set_option synthInstance.maxHeartbeats 130000

set_option allowUnsafeReducibility true in
attribute [local reducible] CellCalculusRecord.Layout.mesh CellCalculusLayout.mesh
  CellCalculusLayout.layout CellCalculusLayout.modeLayout CellMesh.decodeMesh
  CellCalculusRecord.Layout.layouts CellCalculusLayout.modeLayouts CellLayout.Datum

variable {n k : ℕ} {s : RowShift.Layout n} {P : TensorTy} {C : Type}

private theorem layout_strainSlot (L : CellLayout) :
    (layoutIndex L).strainSlot =
      @CellDatum.lowStrain L.modes L.degCoef L.degSide L.segCount L.presCount L.cornerCount := rfl

set_option maxHeartbeats 150000 in
/-- Replay the verified arithmetic on the ordinary row decoder before
transporting its static variables to the paper's cell order. -/
theorem nativeModeEntry_eval (l : FiniteLayout P s k) (K : Fin n) (ι : (s.mesh.cells K).resolved)
    (radial height : TensorMap [P] [BasisCoefficients (FiniteLayout.basisDegree s K)])
    (w : Tensor P) (hBox : IsCellBox ((l.toLayout.mesh w).box K))
    (hBasis : (nativeBases radial height w).Matches (l.toLayout.layouts w K).bases)
    (hSide : (NativeMode s K ι.val).degSide + 1 ≤ (NativeMode s K ι.val).degCoef)
    (d d' : faceDatum s K ι.val) :
    let L := (l.toLayout.layouts w K).layout ι.val
    let B := (nativeBases radial height w).decode
    let t := CellLeaf.decode l.leaf w K
    let field := project (l.leafField K ι).coefficients w
    readComplex (nativeModeEntry l K ι radial height d d') w =
      ((finiteComponentMoments L.box (BasisPolynomials.ofBases B L.degCoef L.degSide)).energyForm
        (layoutIndex L) s.rows.azimuthOrder (fun _ => t.hessFloor ι.val)
          (fun _ => t.curlHessFloor ι.val) (fun _ => 0)) d d'
      + finiteLowSlotFormWithBases L field
          (slotBasisTable L.degCoef B.radialCoef) (slotBasisTable L.degCoef B.heightCoef) d d' := by
  intro L B t field
  let W := MomentWalls.fromMap (l.toLayout.endpoints K)
  let S := NativeMode s K ι.val
  let p : S.degCoef < FiniteLayout.basisDegree s K + 1 :=
    Nat.lt_succ_of_le (Finset.le_sup (f := fun β => ((s.mesh.cells K).degree β).2) ι.property)
  have q : S.degSide < FiniteLayout.basisDegree s K + 1 := (Nat.lt_of_succ_le hSide).trans p
  have hW : W.decode w = L.box :=
    MomentWalls.fromMap_eval _ w _ (l.toLayout.endpoints_eq w K)
  let rd := fun m (e : Fin 2) => modeFace l K ι radial height q m ⟨e.val,by omega⟩
  let ht := fun m (e : Fin 2) => modeFace l K ι radial height q m ⟨e.val+2,by omega⟩
  let ord := Fintype.equivFin S.modes
  let M := finiteComponentMomentMaps W (BasisPolynomialMaps.ofTables radial height S.degCoef S.degSide p q)
  let G := lowGramMap (l.leafField K ι).coefficients (slotBasisMap radial S.degCoef p)
    (slotBasisMap height S.degCoef p) W
  rw [nativeModeEntry, dite_eq_left q, complexAdd_eval]
  change readComplex (highEnergyEntry M ord (layoutIndex S).strainSlot rd ht
      s.rows.azimuthOrder (selectedFloor l K ι 0) (selectedFloor l K ι 1) d d') w +
    readComplex (lowEnergyEntry (layoutIndex S) (Fintype.equivFin _) G d d') w = _
  apply congrArg₂ (· + ·)
  · have hhi := highEnergyEntry_eval (layoutIndex L) M ord rd ht s.rows.azimuthOrder
      (selectedFloor l K ι 0) (selectedFloor l K ι 1) w
      (fun m e a b j d => modeFace_eval l K ι radial height q w hBox hBasis m ⟨e.val,by omega⟩ a b j d)
      (fun m e a b j d => modeFace_eval l K ι radial height q w hBox hBasis m ⟨e.val+2,by omega⟩ a b j d)
      (finiteComponentMomentMaps_axis W _ w) d d'
    have hm : M.decode w = finiteComponentMoments L.box
        (BasisPolynomials.ofBases B L.degCoef L.degSide) := by
      dsimp only [M]
      rw [finiteComponentMomentMaps_eval, hW, BasisPolynomialMaps.ofTables_decode]
      rfl
    rw [hm] at hhi
    have h₀ : readReal (selectedFloor l K ι 0) w = t.hessFloor ι.val :=
      selectedFloor_eval l K ι 0 w
    have h₁ : readReal (selectedFloor l K ι 1) w = t.curlHessFloor ι.val :=
      selectedFloor_eval l K ι 1 w
    rw [h₀, h₁] at hhi
    conv at hhi =>
      lhs
      arg 1
      arg 3
      rw [layout_strainSlot]
    conv =>
      lhs
      arg 1
      arg 3
      rw [layout_strainSlot]
    exact hhi
  · rw [lowEnergyEntry_eval (layoutIndex S), finiteLowSlotFormWithBases]
    have slots : slotRow (layoutIndex S) = slotRow (layoutIndex L) := by
      funext σ d
      rcases σ with ⟨m, slot⟩
      cases slot with
      | strain a b j t =>
        by_cases same : d = CellDatum.lowStrain m a b j t <;>
          simp only [slotRow, slotIndex, layoutIndex, same, ite_true, ite_false]
      | velocity a j t =>
        by_cases same : d = CellDatum.lowVelocity m a j t <;>
          simp only [slotRow, slotIndex, layoutIndex, same, ite_true, ite_false]
    rw [slots]
    have hG : project G w =
        ((localSlotGram L.degCoef _ _).eval (slotGramArgs field
          (slotBasisTable L.degCoef B.radialCoef) (slotBasisTable L.degCoef B.heightCoef)
          L.box.r₁ L.box.r₂ L.box.z₁ L.box.z₂)).get .here := by
      unfold project G
      rw [lowGramMap_eval]
      simp only [project, slotBasisMap_eval, B, nativeBases, BasisTables.decode]
      have hr₁ : readReal W.rLo w = L.box.r₁ := congrArg CellBox.r₁ hW
      have hr₂ : readReal W.rHi w = L.box.r₂ := congrArg CellBox.r₂ hW
      have hz₁ : readReal W.zLo w = L.box.z₁ := congrArg CellBox.z₁ hW
      have hz₂ : readReal W.zHi w = L.box.z₂ := congrArg CellBox.z₂ hW
      rw [hr₁, hr₂, hz₁, hz₂]
      rfl
    rw [hG]

end
end AlpogeBuckmaster.Translation.EnergyLeaf
