import Translation.EnergyLeafNativeBlocks

namespace AlpogeBuckmaster.Translation.EnergyLeaf

open NumericalCertificates RealNode ComplexNode CellPolynomials Polynomial Matrix
open Breakdown Breakdown.CertCell Breakdown.CertCell.CellCalculus Breakdown.CellCert.CellAnalysis
open Breakdown.CellCert.CellEnergy Breakdown.CellCert.CellFormula
open CellCalculusRecord
open TensorMap (pipeMaps_eval)
open Classical
open private faceDatum from Translation.EnergyLeafNativeFaceReplay
open private nativeBases from Translation.EnergyLeafNativeOperands
open private packModeForms from Translation.EnergyLeaf
open private skeletonRow datum_eq from Translation.CellCalculusRecordCore
open private nativeModeForm nativeEnergyBlocks from Translation.EnergyLeafNativeBlocks

noncomputable section

set_option synthInstance.maxHeartbeats 130000

set_option allowUnsafeReducibility true in
attribute [local reducible] CellCalculusRecord.Layout.mesh CellCalculusLayout.mesh
  CellCalculusLayout.layout CellCalculusLayout.modeLayout CellMesh.decodeMesh
  FiniteLayout.withCharges FiniteLayout.decodeWithPins FiniteLayout.fields FiniteLayout.decode
  CellCalculusRecord.withPinProfiles CellCalculusRecord.Fields.toPaper
  CellCalculusRecord.Layout.layouts CellCalculusLayout.modeLayouts CellLayout.Datum

variable {n k : ℕ} {s : RowShift.Layout n} {P : TensorTy} {C : Type}

private abbrev ModeMatrices {ι : Type} (datum : ι → Type) :=
  ∀ i, Matrix (datum i) (datum i) ℂ

private abbrev BlockIndex {ι : Type} (datum : ι → Type) (ports pins : ℕ) :=
  ((Σ i, datum i) ⊕ Fin ports) ⊕ (Fin pins ⊕ Fin pins)

private theorem packModeForms_heq {ι κ : Type} [dι : DecidableEq ι] [dκ : DecidableEq κ]
    {A : ι → Type} {B : κ → Type} (labels : ι = κ) (shape : HEq A B)
    (F : ModeMatrices A) (G : ModeMatrices B) (matched : HEq F G)
    {ports ports' pins : ℕ} (portCount : ports = ports')
    (index : BlockIndex A ports pins = BlockIndex B ports' pins)
    (a b : BlockIndex A ports pins) (u v : BlockIndex B ports' pins)
    (row₀ : cast index a = u) (row₁ : cast index b = v) :
    packModeForms F ports pins a b = packModeForms G ports' pins u v := by
  subst u
  subst v
  subst κ
  have shapes := eq_of_heq shape
  subst B
  subst ports'
  have instances : dι = dκ := Subsingleton.elim _ _
  subst dκ
  have forms := eq_of_heq matched
  rw [forms]
  simp only [cast_eq]

private theorem fieldsPaperRow_refl (D : CellLayerData k C nE nM)
    (f : Fields k D.mesh) (K : Fin D.mesh.count) :
    f.paperRow D rfl K = Equiv.refl _ := rfl

set_option maxHeartbeats 160000 in
private theorem paperRow_symm_cast (l : FiniteLayout P s k) (w : Tensor P)
    (D : CellLayerData k C nE nM) (same : l.toLayout.mesh w = D.mesh)
    (K : Fin D.mesh.count) :
    let Q := l.withCharges w D same
    let R := l.decode w D same
    let I := K.cast (congrArg CellMesh.count same).symm
    ∀ (alignment : Native s l.ports k I = CellIndex Q.mesh K (R.layouts K) (R.portCount K) k)
      (x : Fin (l.rowCount I)),
      cast alignment ((l.cellRow I).symm x) = (l.paperRow w D same K).symm x := by
  intro Q R I alignment x
  have fieldRow : ∃ e, (l.fields w D same).paperRow Q same K = Equiv.cast e := by
    -- The equivalence defined by mesh transport is a cast.
    have claim {M : CellMesh} (f : Fields k M) (D' : CellLayerData k C nE nM)
        (hm : M = D'.mesh) (J : Fin D'.mesh.count) :
        ∃ e, f.paperRow D' hm J = Equiv.cast e := by
      subst M
      exact ⟨rfl, fieldsPaperRow_refl D' f J⟩
    exact claim (l.fields w D same) Q same K
  obtain ⟨e, fieldRow⟩ := fieldRow
  unfold FiniteLayout.paperRow
  erw [fieldRow]
  dsimp only
  erw [← Equiv.cast_trans e (l.toLayout.cellIndex_eq w I), Equiv.symm_trans_apply,
    ← Equiv.cast_symm, Equiv.cast_apply]

private def DecodedEnergyBlocksAgree (l : FiniteLayout P s k)
    (radial height : (I : Fin n) → TensorMap [P] [BasisCoefficients (FiniteLayout.basisDegree s I)])
    (w : Tensor P) (D : CellLayerData k C nE nM) (same : l.toLayout.mesh w = D.mesh)
    (K : Fin D.mesh.count) : Prop :=
    let R := l.decodeWithPins w D same
    let T := l.energyTables radial height w D same K
    let row := l.paperRow w D same K
    let I := Fin.cast (congrArg CellMesh.count same).symm K
    ∀ i j : Fin (l.rowCount I),
      nativeEnergyBlocks l I (radial I) (height I) w ((l.cellRow I).symm i) ((l.cellRow I).symm j) =
        finiteEnergyLeafForm R K T.basis (T.mode R) (row.symm i) (row.symm j)

set_option maxHeartbeats 170000 in
set_option maxRecDepth 3000 in
private theorem decodedEnergyBlocks_aligned (l : FiniteLayout P s k)
    (radial height : (I : Fin n) → TensorMap [P] [BasisCoefficients (FiniteLayout.basisDegree s I)])
    (w : Tensor P) (cert : Breakdown.ExtendedCertificateData k)
    (pieces : (Fin k → ℝ) → Breakdown.PieceWeights C nE nM)
    (bounds : (Fin k → ℝ) → Breakdown.HarmonicBounds)
    (refField : ℝ → Breakdown.Space → Breakdown.Space)
    (givenHess : ℝ → Breakdown.Space → (Breakdown.Space →L[ℝ] Breakdown.Space →L[ℝ] Breakdown.Space))
    (givenLabels : Finset (ℤ × ℤ)) (rows : RowValues n cert.rowCount)
    (model : ModelPolys n) (errors : Fin n → ModelErrors) (charges : Option (Fin n) → ModeCharges)
    (pins : Fin k → CellMatField n) (actuators : Fin k → CellVecField n)
    (coercivity formCoercivity pinWeight : ℝ) (K : Fin n) :
    let A : CellLayerData k C nE nM :=
      ⟨cert,pieces,bounds,refField,givenHess,givenLabels,s.rows.azimuthOrder,l.toLayout.mesh w,rows,model,
        errors,charges,pins,actuators,coercivity,formCoercivity,pinWeight⟩
    DecodedEnergyBlocksAgree l radial height w A rfl K := by
  intro A
  unfold DecodedEnergyBlocksAgree
  dsimp only
  intro i j
  let I : Fin n := K
  let R := l.decodeWithPins w A rfl
  let T := l.energyTables radial height w A rfl K
  have tbl : T.basis = nativeBases (radial I) (height I) w := rfl
  let a := (l.cellRow I).symm i
  let b := (l.cellRow I).symm j
  let PIdx := CellIndex A.mesh K (R.layouts K) (R.portCount K) k
  have modeEq (ι : (s.mesh.cells I).resolved) :
      nativeModeForm l I (radial I) (height I) w ι =
        finiteModeBlockForm R K ι T.basis (T.mode R ι) := by
    as_aux_lemma =>
      let L := (l.toLayout.layouts w I).layout ι.val
      let t := CellLeaf.decode l.leaf w I
      have box : A.mesh.box K = L.box := rfl
      have floor₀ : (T.mode R ι).hessFloor = t.hessFloor ι.val := rfl
      have floor₁ : (T.mode R ι).curlHessFloor = t.curlHessFloor ι.val := rfl
      have field : (T.mode R ι).localMatrix = project (l.leafField I ι).coefficients w := rfl
      let nativeTables : ModeTables (T.radialDegree ι) (T.heightDegree ι) :=
        ⟨t.hessFloor ι.val, t.curlHessFloor ι.val, project (l.leafField I ι).coefficients w⟩
      have tables : T.mode R ι = nativeTables :=
        congrArg₂ (fun (floors : ℝ × ℝ) coeff =>
          (⟨floors.1, floors.2, coeff⟩ : ModeTables (T.radialDegree ι) (T.heightDegree ι)))
          (congrArg₂ Prod.mk floor₀ floor₁) field
      funext d e
      simp only [nativeModeForm, finiteModeBlockForm, box, tables, tbl, nativeTables]
      rfl
  let NativeLabels := (s.mesh.cells I).resolved
  let PaperLabels := A.mesh.resolved K
  let NativeDatum (ι : NativeLabels) := faceDatum s I ι.val
  let PaperDatum (ι : PaperLabels) := ((R.layouts K).layout ι.val).Datum
  have labels : (↥NativeLabels : Type) = ↥PaperLabels := rfl
  have shape : HEq NativeDatum PaperDatum :=
    heq_of_eq (funext fun ι => datum_eq s (skeletonRow s) (l.toLayout.rowData w) I ι.val)
  let F : ModeMatrices NativeDatum := nativeModeForm l I (radial I) (height I) w
  let G : ModeMatrices PaperDatum := fun ι => finiteModeBlockForm R K ι T.basis (T.mode R ι)
  have modesEq : (F : ModeMatrices PaperDatum) = G := funext modeEq
  have matched : HEq F G := heq_of_eq modesEq
  let alignment : Native s l.ports k I = PIdx := (l.toLayout.cellIndex_eq w I).symm
  let row := l.paperRow w A rfl K
  let u : PIdx := row.symm i
  let v : PIdx := row.symm j
  change nativeEnergyBlocks l I (radial I) (height I) w a b = packModeForms G (R.portCount K) k u v
  exact packModeForms_heq labels shape F G matched rfl alignment a b u v
    (paperRow_symm_cast l w A rfl K alignment i) (paperRow_symm_cast l w A rfl K alignment j)


set_option maxHeartbeats 140000 in
private theorem decodedEnergyBlocks (l : FiniteLayout P s k)
    (radial height : (I : Fin n) → TensorMap [P] [BasisCoefficients (FiniteLayout.basisDegree s I)])
    (w : Tensor P) (D : CellLayerData k C nE nM) (same : l.toLayout.mesh w = D.mesh)
    (K : Fin D.mesh.count) (hOrder : D.azimuthOrder = s.rows.azimuthOrder) :
    DecodedEnergyBlocksAgree l radial height w D same K := by
  cases D with
  | mk cert pieces bounds refField givenHess givenLabels azimuth mesh rows model errors
      charges pins actuators coercivity formCoercivity pinWeight =>
    change l.toLayout.mesh w = mesh at same
    subst mesh
    change azimuth = s.rows.azimuthOrder at hOrder
    subst azimuth
    exact decodedEnergyBlocks_aligned l radial height w cert pieces bounds refField givenHess givenLabels
      rows model errors charges pins actuators coercivity formCoercivity pinWeight K

end
end AlpogeBuckmaster.Translation.EnergyLeaf
