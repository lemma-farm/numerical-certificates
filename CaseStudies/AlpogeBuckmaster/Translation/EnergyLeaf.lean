import Translation.EnergyLeafBasis
import Translation.EnergyLeafQuadrature
import Translation.EnergyLeafLowSlots

namespace AlpogeBuckmaster.Translation.EnergyLeaf

open NumericalCertificates Matrix
open Breakdown.CertCell Breakdown.CertCell.CellCalculus
open Breakdown.CellCert Breakdown.CellCert.CellAnalysis Breakdown.CellCert.CellEnergy
noncomputable section

private theorem basisPolynomials_eq {t : BasisTables count} {B : CellBases}
    (h : t.Matches B) (Q q : ℕ) (hQ : Q < count) (hq : q < count) :
    BasisPolynomials.ofBases t.decode Q q = BasisPolynomials.ofBases B Q q := by
  unfold BasisPolynomials.ofBases
  congr 1
  · funext j
    exact t.radialPoly_eq h (j.isLt.trans_le (Nat.succ_le_of_lt hQ))
  · funext l
    exact t.heightPoly_eq h (l.isLt.trans_le (Nat.succ_le_of_lt hQ))
  · funext j
    exact t.radialPoly_eq h (j.isLt.trans_le (Nat.succ_le_of_lt hq))
  · funext l
    exact t.heightPoly_eq h (l.isLt.trans_le (Nat.succ_le_of_lt hq))

private theorem slotBasisTable_eq {c : Tensor ⟨.real,[count,count]⟩} {coeff : ℕ → ℕ → ℝ}
    (h : ∀ (j i : Fin count), i ≤ j → c (pairCoord j i) = coeff j.val i.val)
    (Q : ℕ) (hQ : Q < count) :
    slotBasisTable Q (basisCoefficient c) = slotBasisTable Q coeff := by
  funext o
  let j : Fin (Q+1) := o 0
  let i : Fin (Q+1) := o 1
  change (if i.val ≤ j.val then basisCoefficient c j.val i.val else 0) =
    if i.val ≤ j.val then coeff j.val i.val else 0
  split_ifs with hi
  · have hj' := j.isLt.trans_le (Nat.succ_le_of_lt hQ)
    have hi' := hi.trans_lt hj'
    rw [basisCoefficient, dite_eq_left (show j.val < count ∧ i.val < count from ⟨hj', hi'⟩)]
    exact h ⟨j.val, hj'⟩ ⟨i.val, hi'⟩ hi
  · rfl

/-- The two Hessian floors and physical polynomial for the local matrix of one resolved mode. -/
structure ModeTables (dr dz : ℕ) where
  hessFloor : ℝ
  curlHessFloor : ℝ
  localMatrix : Tensor (LocalCoefficients dr dz)

variable {D : CellLayerData k C nE nM} {R : CellCalculusEntry D}

structure ModeTables.Matches (t : ModeTables dr dz) (R : CellCalculusEntry D)
    (K : Fin D.mesh.count) (ι : D.mesh.resolved K) : Prop where
  hessFloor : t.hessFloor = (R.leaves K).hessFloor ι.1
  curlHessFloor : t.curlHessFloor = (R.leaves K).curlHessFloor ι.1
  localMatrix : ∀ p ∈ (D.mesh.box K).rect,
    (R.leaves K).localMatrix ι.1 p = decodeLocalCoefficients t.localMatrix p

private def modeFormFromValues (L : CellFormula.CellLayout) (box : CellBox) (order : ℕ)
    (basis : BasisTables count) (t : ModeTables dr dz) : Matrix L.Datum L.Datum ℂ :=
  let B := basis.decode
  let moments := finiteComponentMoments box (BasisPolynomials.ofBases B L.degCoef L.degSide)
  moments.energyForm (layoutIndex L) order (fun _ => t.hessFloor)
      (fun _ => t.curlHessFloor) (fun _ => 0)
    + finiteLowSlotFormWithBases L t.localMatrix (slotBasisTable L.degCoef B.radialCoef)
      (slotBasisTable L.degCoef B.heightCoef)

/-- Compute the mode block from the same finite basis coefficients in both contributions. -/
def finiteModeBlockForm (R : CellCalculusEntry D) (K : Fin D.mesh.count) (ι : D.mesh.resolved K)
    (basis : BasisTables count) (t : ModeTables dr dz) :
    Matrix ((R.layouts K).layout ι.1).Datum ((R.layouts K).layout ι.1).Datum ℂ :=
  modeFormFromValues ((R.layouts K).layout ι.val) (D.mesh.box K) D.azimuthOrder basis t

theorem finiteModeBlockForm_eq (K : Fin D.mesh.count) (ι : D.mesh.resolved K)
    (basis : BasisTables count) (t : ModeTables dr dz)
    (hLayout : IsCellModeLayouts D.azimuthOrder D.mesh K (R.layouts K))
    (hBasis : basis.Matches (R.layouts K).bases)
    (hQ : ((R.layouts K).layout ι.1).degCoef < count)
    (hMode : t.Matches R K ι) :
    finiteModeBlockForm R K ι basis t = modeBlockForm D R K ι := by
  let L := (R.layouts K).layout ι.1
  let B := (R.layouts K).bases
  obtain ⟨_, _, _, _, valid⟩ := hLayout.layout_valid ι.1 ι.2
  have hq : L.degSide < count := (Nat.lt_of_succ_le valid.degSide_le).trans hQ
  have hbox : L.box = D.mesh.box K := valid.box_eq
  have hbases : L.bases = B := valid.bases_eq
  have hm : finiteComponentMoments (D.mesh.box K)
      (BasisPolynomials.ofBases basis.decode L.degCoef L.degSide) =
        paperComponentMoments (D.mesh.box K) B L.degCoef L.degSide := by
    rw [basisPolynomials_eq hBasis _ _ hQ hq]
    exact finiteComponentMoments_eq valid.box_valid B _ _
  have hL : IsCellBox L.box := hbox.symm ▸ valid.box_valid
  have hr : slotBasisTable L.degCoef basis.decode.radialCoef =
      slotBasisTable L.degCoef L.bases.radialCoef := by
    rw [hbases]
    exact slotBasisTable_eq hBasis.radial L.degCoef hQ
  have hz : slotBasisTable L.degCoef basis.decode.heightCoef =
      slotBasisTable L.degCoef L.bases.heightCoef := by
    rw [hbases]
    exact slotBasisTable_eq hBasis.height L.degCoef hQ
  have hlocal : ∀ p ∈ L.box.rect, (R.leaves K).localMatrix ι.1 p = decodeLocalCoefficients t.localMatrix p := by
    rw [hbox]
    exact hMode.localMatrix
  unfold finiteModeBlockForm modeFormFromValues modeBlockForm
  change (finiteComponentMoments (D.mesh.box K)
    (BasisPolynomials.ofBases basis.decode L.degCoef L.degSide)).energyForm (layoutIndex L) D.azimuthOrder
      (fun _ => t.hessFloor) (fun _ => t.curlHessFloor) (fun _ => 0) +
    finiteLowSlotFormWithBases L t.localMatrix (slotBasisTable L.degCoef basis.decode.radialCoef)
      (slotBasisTable L.degCoef basis.decode.heightCoef) = _
  rw [ComponentMoments.energyForm_eq (layoutIndex L) hm, hMode.hessFloor, hMode.curlHessFloor,
    finiteLowSlotFormWithBases_eq L hL t.localMatrix _ _ _ hr hz hlocal]

private def packModeForms {ι : Type} {datum : ι → Type} [DecidableEq ι]
    (F : ∀ i, Matrix (datum i) (datum i) ℂ) (ports pins : ℕ) :
    Matrix (((Σ i, datum i) ⊕ Fin ports) ⊕ (Fin pins ⊕ Fin pins))
      (((Σ i, datum i) ⊕ Fin ports) ⊕ (Fin pins ⊕ Fin pins)) ℂ :=
  Matrix.fromBlocks (Matrix.fromBlocks (Matrix.blockDiagonal' F) 0 0 0) 0 0 0

open Classical in
/-- Assemble the computed resolved blocks in the paper's cell index order. -/
def finiteEnergyLeafForm (R : CellCalculusEntry D) (K : Fin D.mesh.count)
    (basis : BasisTables count) {dr dz : D.mesh.resolved K → ℕ}
    (t : (ι : D.mesh.resolved K) → ModeTables (dr ι) (dz ι)) :
    Matrix (CellIndex D.mesh K (R.layouts K) (R.portCount K) k)
      (CellIndex D.mesh K (R.layouts K) (R.portCount K) k) ℂ :=
  packModeForms (fun ι => finiteModeBlockForm R K ι basis (t ι)) (R.portCount K) k

open Classical in
/-- Exact finite energy-leaf matrix on all cell variables, including the zero auxiliary blocks. -/
theorem finiteEnergyLeafForm_eq (K : Fin D.mesh.count)
    (basis : BasisTables count) {dr dz : D.mesh.resolved K → ℕ}
    (t : (ι : D.mesh.resolved K) → ModeTables (dr ι) (dz ι))
    (hLayout : IsCellModeLayouts D.azimuthOrder D.mesh K (R.layouts K))
    (hBasis : basis.Matches (R.layouts K).bases)
    (hQ : ∀ ι : D.mesh.resolved K, ((R.layouts K).layout ι.1).degCoef < count)
    (hMode : ∀ ι, (t ι).Matches R K ι) :
    finiteEnergyLeafForm R K basis t = energyLeafForm D R K := by
  have blocks : (fun ι => finiteModeBlockForm R K ι basis (t ι)) = modeBlockForm D R K := by
    funext ι
    exact finiteModeBlockForm_eq K ι basis (t ι) hLayout hBasis (hQ ι) (hMode ι)
  unfold finiteEnergyLeafForm packModeForms energyLeafForm
  rw [blocks]

end
end AlpogeBuckmaster.Translation.EnergyLeaf
