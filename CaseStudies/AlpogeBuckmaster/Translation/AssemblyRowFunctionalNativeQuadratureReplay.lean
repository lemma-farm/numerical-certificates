import Translation.AssemblyRowFunctionalNativeStaticQuadrature
import Translation.AssemblyRowFunctionalNativeMatrixReplay
import Translation.AssemblyGammaNativeRangeRowAlignment
import Translation.AssemblyGammaNativeProjection
import Translation.AssemblyEntryChecksNativeRemainderSource
import Translation.TreeRowNativeDatumData
import Translation.CellReductionCreditDatumAxes

namespace AlpogeBuckmaster.Translation.InstanceData.Reduction.Native

open NumericalCertificates RealNode ComplexNode TreeCandidate.Program
open Breakdown.CertCell Assembly CellCalculus CellCalculusRecord
open Breakdown.CellCert.CellAnalysis Breakdown.CellCert.CellFormula
open AssemblyRows AssemblyRows.NativeBand AssemblyCellBlocks.Packed
open AssemblyEntryChecksNative (nativeRowShiftWitness nativeRowWitness_matches rowSource_native)
open CellReductionCredit (constant constant_eval ScalarMap scalarAt DatumAxes layoutAxes)
open private meshAt from Translation.CellLeafBasisCandidate
open private quadratureEntry quadratureOperand quadratureDatum datumOperand from Translation.AssemblyRowFunctionalNativeStaticQuadrature
open private finiteDatumRow from Translation.AssemblyRowMapQuadrature
open private skeletonRow datum_eq from Translation.CellCalculusRecordCore
open private wallEndpoint wallEndpoint_eval from Translation.CellCalculusRecord
open private layout_eq from Translation.TreeRowNative
open private paperNativeIndex nativePaperRow_read from Translation.AssemblyGammaNativeRangeLink
noncomputable section
set_option hygiene false
set_option maxHeartbeats 1800000
set_option maxRecDepth 2400
set_option allowUnsafeReducibility true in
attribute [local reducible] InputLayout.inputs CoverViews.rawEntries
  CellCalculusRecord.FiniteLayout.withCharges CellCalculusRecord.FiniteLayout.decodeWithPins
  CellCalculusRecord.FiniteLayout.decode TreeRowNative.nativeCell
  CellCalculusRecord.Layout.mesh CellCalculusLayout.mesh CellMesh.decodeMesh

private abbrev chargedDatum {shift : RowShift.Layout n}
    (l : FiniteLayout P shift k) (w : Tensor P) (D : CellLayerData k C e m)
    (same : l.toLayout.mesh w = D.mesh) (K : Fin D.mesh.count)
    (b : CellVar (l.withCharges w D same).mesh K ((l.decodeWithPins w D same).layouts K)) :
    TreeRowNative.PaperVar l w D same K := b

private theorem chargedDatumSelected {shift : RowShift.Layout n}
    (l : FiniteLayout P shift k) (w : Tensor P) (D : CellLayerData k C e m)
    (same : l.toLayout.mesh w = D.mesh) (K : Fin D.mesh.count)
    (b : CellVar (l.withCharges w D same).mesh K ((l.decodeWithPins w D same).layouts K)) :
    paperNativeIndex (l := l) w D same K (.inl (.inl b)) =
      .inl (.inl (TreeRowNative.datumEquiv l w D same K (chargedDatum l w D same K b))) :=
  rfl

private theorem chargedDatum_proj {shift : RowShift.Layout n}
    (l : FiniteLayout P shift k) (w : Tensor P) (D : CellLayerData k C e m)
    (same : l.toLayout.mesh w = D.mesh) (K : Fin D.mesh.count)
    (b : CellVar (l.withCharges w D same).mesh K ((l.decodeWithPins w D same).layouts K)) :
    let c := chargedDatum l w D same K b
    let d := TreeRowNative.datumEquiv l w D same K c
    d.1.val = b.1.val ∧ HEq d.2 b.2 :=
  ⟨TreeRowNative.datum_label l w D same K _, TreeRowNative.datum_data_heq l w D same K _⟩

private theorem chargedOwnValue_eq {shift : RowShift.Layout n}
    (l : FiniteLayout P shift k) (w : Tensor P) (D : CellLayerData k C e m)
    (same : l.toLayout.mesh w = D.mesh) (K : Fin D.mesh.count)
    (b : CellVar (l.withCharges w D same).mesh K ((l.decodeWithPins w D same).layouts K))
    (basis : EnergyLeaf.BasisTables count) (azimuth frequency : (ℤ × ℤ) → ℝ) (test : Fin 3 → CellPoly) :
    let b' := TreeRowNative.datumEquiv l w D same K (chargedDatum l w D same K b)
    let J := TreeRowNative.nativeCell l w D same K
    let L' := CellCalculusLayout.layout shift (l.toLayout.rowData w) J b'.1.val
    let L := ((l.decodeWithPins w D same).layouts K).layout b.1.val
    let slot := cast (datum_eq shift (skeletonRow shift) (l.toLayout.rowData w) J b'.1.val) b'.2
    finiteOwnRowVector L' basis (azimuth b'.1.val) (frequency b'.1.val) test slot =
      finiteOwnRowVector L basis (azimuth b.1.val) (frequency b.1.val) test b.2 := by
  intro b' J L' L slot
  have projection := chargedDatum_proj l w D same K b
  have eq : L' = L := by
    unfold L' L
    rw [projection.1]
    exact (layout_eq l w D same K b.1.val).symm
  have convert {A B : CellLayout} (h : A = B) {x : A.Datum} {y : B.Datum} (d : HEq x y)
      (α ω : ℝ) : finiteOwnRowVector A basis α ω test x = finiteOwnRowVector B basis α ω test y := by
    subst B
    exact congrArg (finiteOwnRowVector A basis α ω test) (eq_of_heq d)
  exact (convert eq ((cast_heq _ b'.2).trans projection.2) _ _).trans
    (congrArg₂ (fun α ω => finiteOwnRowVector L basis α ω test b.2)
      (congrArg azimuth projection.1) (congrArg frequency projection.1))

private theorem nativeOwnDatum_at_eq {axes₁ axes₂ : DatumAxes} (eq : axes₁ = axes₂)
    (volume : OwnVolumeViews P count) (test : Fin 3 → Values P (CMat (d+1) (d+1)))
    (azimuth frequency : ScalarMap P) (f : OwnFaceViews P segs psegs side)
    {x : CellDatum axes₁.modes axes₁.volumeDegree side segs psegs axes₁.cornerCount}
    {y : CellDatum axes₂.modes axes₂.volumeDegree side segs psegs axes₂.cornerCount} (datum : HEq x y) :
    nativeOwnRowVector volume f test azimuth frequency x =
      nativeOwnRowVector volume f test azimuth frequency y := by
  subst axes₂
  exact congrArg (nativeOwnRowVector volume f test azimuth frequency) (eq_of_heq datum)

private theorem chargedOwnColumn_at {shift : RowShift.Layout n}
    (l : FiniteLayout P shift k) (w : Tensor P) (D : CellLayerData k C e m)
    (same : l.toLayout.mesh w = D.mesh) (K : Fin D.mesh.count)
    (b : CellVar (l.withCharges w D same).mesh K ((l.decodeWithPins w D same).layouts K))
    (basis : EnergyLeaf.BasisTables count) (volume : OwnVolumeViews P count)
    (faces : NativePivotBases P shift) (test : Fin 3 → Values P (CMat (d+1) (d+1)))
    (φ : Fin 3 → CellPoly) (testAt : ∀ j, rowTestPolynomial (test j) w = φ j)
    (frequency : (ℤ × ℤ) → ScalarMap P) (ω : (ℤ × ℤ) → ℝ)
    (frequencyAt : ∀ tag, scalarAt (frequency tag) w = ω tag)
    (axis : ((l.toLayout.mesh w).box (TreeRowNative.nativeCell l w D same K)).r₁ = 0 ↔
      (shift.mesh.cells (TreeRowNative.nativeCell l w D same K)).axis = true)
    (valid : IsCellBox ((l.toLayout.mesh w).box (TreeRowNative.nativeCell l w D same K)))
    (volumeBox : volume.box w = D.mesh.box K) (volumeBases : volume.bases w = basis.decode)
    (pass : IncludedAt w (l.toLayout.pivotBasisCertificate faces).premise
      (l.toLayout.pivotBasisCertificate faces).conclusion) :
    let J := TreeRowNative.nativeCell l w D same K
    let b' := TreeRowNative.datumEquiv l w D same K (chargedDatum l w D same K b)
    let f := packedOwnFaceViews l.toLayout faces J b'.1
    let L := (l.decodeWithPins w D same).layouts K |>.layout b.1.val
    rowComplexAt (nativeOwnRowVector volume f test
      (constant (labelAzimuth ProfileKey.azimuthOrder b'.1.val)) (frequency b'.1.val) b'.2) w =
      finiteOwnRowVector L basis (labelAzimuth ProfileKey.azimuthOrder b.1.val) (ω b.1.val) φ b.2 := by
  intro J b' f L
  let L' := CellCalculusLayout.layout shift (l.toLayout.rowData w) J b'.1.val
  let x : L'.Datum := cast (datum_eq shift (skeletonRow shift) (l.toLayout.rowData w) J b'.1.val) b'.2
  have fGood : f.Matches L' w := packedOwnFaceViews_matches l.toLayout faces J b'.1 w axis valid pass
  have volumeAt : volume.box w = L'.box := volumeBox.trans (meshAt same.symm K).1
  have own := nativeOwnRowVector_eval L' basis volume f test
    (constant (labelAzimuth ProfileKey.azimuthOrder b'.1.val)) (frequency b'.1.val)
    w φ (fun j => (testAt j).symm) volumeAt volumeBases fGood valid x
  rw [constant_eval, frequencyAt] at own
  have numeric := chargedOwnValue_eq l w D same K b basis
    (fun tag => labelAzimuth ProfileKey.azimuthOrder tag) ω φ
  dsimp only at numeric
  have physical := own.trans numeric
  let A := DatumAxes.ofLayout (CellCalculusLayout.layout shift (skeletonRow shift) J b'.1.val)
  let B := DatumAxes.ofLayout L'
  have sameAxes : A = B := layoutAxes shift (skeletonRow shift) (l.toLayout.rowData w) J b'.1.val
  let slotA : A.Datum := b'.2
  let slotB : B.Datum := x
  have slotEq : HEq slotA slotB :=
    (cast_heq (datum_eq shift (skeletonRow shift) (l.toLayout.rowData w) J b'.1.val) b'.2).symm
  have operands := nativeOwnDatum_at_eq sameAxes volume test
    (constant (labelAzimuth ProfileKey.azimuthOrder b'.1.val)) (frequency b'.1.val) f
    (x := slotA) (y := slotB) slotEq
  exact (congrArg (fun u => rowComplexAt u w) operands).trans physical

set_option allowUnsafeReducibility true in
attribute [local reducible] Matrix CellCalculusLayout.layout CellCalculusLayout.modeLayout
  AssemblyCellBlocks.decodeAssembly AssemblyCellBlocks.decodeBlocks CellPlan.axes
  CellPlan.Inputs.blockTables CellPlan.tables

variable {n width c e m : ℕ} {P : TensorTy}
variable (s : Reduction.Layout n width c e m) (a : Sources s P) (v : InputLayout s a)
variable (radial height : ∀ K, Values P (EnergyLeaf.BasisCoefficients
  (FiniteLayout.basisDegree (rowLayout s).rowShift K)))
variable (faces : NativePivotBases P (rowLayout s).rowShift) (degree : Fin n → ℕ)
variable (w : Tensor P)

local notation "shift" => (rowLayout s).rowShift
local notation "layout₀" => CellCalculusRecord.FiniteLayout.forReduction s a.reduction a.cells

local notation "I" => v.inputs s a w
private theorem quadrature_native_at (J : Fin n) (i : Fin (v.cellPlan.rows J))
    (j : Fin ((layout₀).rowCount J)) :
    read (v.rowQuadrature s a radial height faces degree J) w (pairCoord i j) =
      rowComplexAt (quadratureOperand s a v radial height faces degree J i
        (((layout₀).cellRow J).symm j)) w := by
  unfold InputLayout.rowQuadrature
  refine (RowMapProgram.stack_at _ w i _).trans ?_
  simp only [quadratureEntry, rowComponentMap_eval, Bool.false_eq_true, ↓reduceIte]

local notation "B" => entries s a v.shells v.offset w
local notation "D₀" => v.layerSource s a w
local notation "same" => v.sameMesh s a w
local notation "basis" => fun K => (v.rowEnergy s a w radial height K).basis
local notation "idx" K => v.rangeCell s a w K
local notation "Q" => (layout₀).withCharges w D₀ same
local notation "rec₀" => (layout₀).decodeWithPins w D₀ same
local notation "Asm" => AssemblyCellBlocks.decodeAssembly (v.cellPlan.axes layout₀ w D₀ same)
  (v.assembly.blockTables layout₀ w D₀ same) (cellActuatorModel Q)

private theorem datumOperand_at {g : RowShift.Layout n} (cells : FiniteLayout P g k)
    (faces : NativePivotBases P g) (K : Fin n) (b : CellCalculusRecord.NativeVar g K)
    (label : CellMesh.Key) (test : Fin 3 → Values P (CMat (d+1) (d+1)))
    (volume : OwnVolumeViews P count) (columns : CellMesh.Key → Fin 12 → Coefficients P q)
    (frequency : CellMesh.Key → ScalarMap P) (w : Tensor P) :
    let L := CellCalculusLayout.layout g (skeletonRow g) K b.1.val
    let cross := couplingColumnView L volume (columns b.1.val) b.2
    let face := packedOwnFaceViews cells.toLayout faces K b.1
    let own := nativeOwnRowVector volume face test (constant (labelAzimuth ProfileKey.azimuthOrder b.1.val))
      (frequency b.1.val) b.2
    rowComplexAt (datumOperand cells faces K b label test volume columns frequency) w =
      (if b.1.val = label then rowComplexAt own w else 0) + rowComplexAt cross w := by
  intro L cross face own
  unfold datumOperand
  dsimp only
  by_cases h : b.1.val = label
  · rw [ite_eq_left h, ite_eq_left h]
    simp only [rowBinaryMap_eval, Bool.false_eq_true, ↓reduceIte]
    rfl
  · rw [ite_eq_right h, ite_eq_right h, zero_add]

private theorem datumRow_eq {ι₀ ι₁ r₀ r₁ : CellMesh.Key} {own₀ own₁ cross₀ cross₁ : ℂ}
    (mode : ι₀ = ι₁) (row : r₀ = r₁) (own : own₀ = own₁) (cross : cross₀ = cross₁) :
    (if ι₀ = r₀ then own₀ else 0) + cross₀ = (if ι₁ = r₁ then own₁ else 0) + cross₁ := by
  subst ι₁ r₁ own₁ cross₁
  rfl

private theorem rowDatumReplay {g : RowShift.Layout n}
    (cells : FiniteLayout P g k) (w : Tensor P) (D : CellLayerData k C e m)
    (sameMesh : cells.toLayout.mesh w = D.mesh) (K : Fin D.mesh.count)
    (b : CellVar (cells.withCharges w D sameMesh).mesh K ((cells.decodeWithPins w D sameMesh).layouts K))
    (A₁ : AssemblyEntry (cells.withCharges w D sameMesh) (cells.decodeWithPins w D sameMesh))
    {deg cnt : Fin D.mesh.count → ℕ} (bd : CrossDegreeBounds A₁ deg)
    (tabs : ∀ K, EnergyLeaf.BasisTables (cnt K)) (i : Fin (A₁.blocks K).rowCount)
    (volume : OwnVolumeViews P (cnt K))
    (faces : NativePivotBases P g) (test : Fin 3 → Values P (CMat (d+1) (d+1)))
    (htest : ∀ j, rowTestPolynomial (test j) w = rowTestPoly (cells.withCharges w D sameMesh) K (A₁.blocks K) i j)
    (label : CellMesh.Key) (labelAt : label = (A₁.blocks K).rowLabel i)
    (frequency : CellMesh.Key → ScalarMap P) (invPeriod : ℝ)
    (frequencyAt : ∀ mode, scalarAt (frequency mode) w = 2 * Real.pi * (labelTime mode : ℝ) * invPeriod)
    (columns : CellMesh.Key → Fin 12 → Coefficients P q)
    (axis : ((cells.toLayout.mesh w).box (TreeRowNative.nativeCell cells w D sameMesh K)).r₁ = 0 ↔
      (g.mesh.cells (TreeRowNative.nativeCell cells w D sameMesh K)).axis = true)
    (valid : IsCellBox ((cells.toLayout.mesh w).box (TreeRowNative.nativeCell cells w D sameMesh K)))
    (volumeBox : volume.box w = D.mesh.box K) (volumeBases : volume.bases w = (tabs K).decode)
    (pass : IncludedAt w (cells.toLayout.pivotBasisCertificate faces).premise
      (cells.toLayout.pivotBasisCertificate faces).conclusion)
    (crossAt :
      let J := TreeRowNative.nativeCell cells w D sameMesh K
      let b' := TreeRowNative.datumEquiv cells w D sameMesh K (chargedDatum cells w D sameMesh K b)
      let L := CellCalculusLayout.layout g (skeletonRow g) J b'.1.val
      rowComplexAt (couplingColumnView L volume (columns b'.1.val) b'.2) w =
        finiteCouplingRowVector (A := A₁) bd K i b.1 (tabs K) b.2) :
    let J := TreeRowNative.nativeCell cells w D sameMesh K
    let b' := TreeRowNative.datumEquiv cells w D sameMesh K (chargedDatum cells w D sameMesh K b)
    rowComplexAt (datumOperand cells faces J b' label test volume columns frequency) w =
      finiteDatumRow (A := A₁) bd tabs K i b ProfileKey.azimuthOrder invPeriod := by
  intro J b'
  have native := datumOperand_at cells faces J b' label test volume columns frequency w
  refine native.trans ?_
  have own := chargedOwnColumn_at cells w D sameMesh K b (tabs K) volume faces test
    (rowTestPoly (cells.withCharges w D sameMesh) K (A₁.blocks K) i) htest
    frequency (fun mode => 2 * Real.pi * (labelTime mode : ℝ) * invPeriod) frequencyAt axis valid volumeBox volumeBases pass
  simpa only [finiteDatumRow] using
    datumRow_eq (chargedDatum_proj cells w D sameMesh K b).1 labelAt own crossAt

private theorem chargedCouplingOperand_eq {sh : RowShift.Layout n}
    (l : FiniteLayout P sh k) (w : Tensor P) (D : CellLayerData k C e m)
    (meshAt : l.toLayout.mesh w = D.mesh) (K : Fin D.mesh.count)
    (b : CellVar (l.withCharges w D meshAt).mesh K ((l.decodeWithPins w D meshAt).layouts K))
    (volume : OwnVolumeViews P count) (columns : (ℤ × ℤ) → Fin 12 → Coefficients P d) :
    let J := TreeRowNative.nativeCell l w D meshAt K
    let b' := TreeRowNative.datumEquiv l w D meshAt K (chargedDatum l w D meshAt K b)
    rowComplexAt (couplingColumnView (CellCalculusLayout.layout sh (skeletonRow sh) J b'.1.val)
        volume (columns b'.1.val) b'.2) w =
    rowComplexAt (couplingColumnView (((l.decodeWithPins w D meshAt).layouts K).layout b.1.val)
        volume (columns b.1.val) b.2) w := by
  intro J b'
  have proj := chargedDatum_proj l w D meshAt K b
  let staticLayout := CellCalculusLayout.layout sh (skeletonRow sh) J b'.1.val
  let liveLayout := CellCalculusLayout.layout sh (l.toLayout.rowData w) J b'.1.val
  let paperLayout := ((l.decodeWithPins w D meshAt).layouts K).layout b.1.val
  have liveAt : liveLayout = paperLayout := by
    unfold liveLayout paperLayout
    rw [proj.1]
    exact (layout_eq l w D meshAt K b.1.val).symm
  have axesAt : DatumAxes.ofLayout staticLayout = DatumAxes.ofLayout paperLayout :=
    (layoutAxes sh (skeletonRow sh) (l.toLayout.rowData w) J b'.1.val).trans
      (congrArg DatumAxes.ofLayout liveAt)
  have convert {src dst : CellLayout}
      (axes : DatumAxes.ofLayout src = DatumAxes.ofLayout dst)
      {x : src.Datum} {y : dst.Datum} (datum : HEq x y)
      (f g : Fin 12 → Coefficients P d) (hg : f = g) :
      rowComplexAt (couplingColumnView src volume f x) w =
        rowComplexAt (couplingColumnView dst volume g y) w := by
    subst g
    cases src
    cases dst
    simp only [DatumAxes.ofLayout, DatumAxes.mk.injEq] at axes
    rcases axes with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    cases eq_of_heq datum
    rfl
  exact convert (src := staticLayout) (dst := paperLayout) axesAt
    (x := b'.2) (y := b.2) proj.2 _ _ (congrArg columns proj.1)

private theorem actuatorQuadrature_at
    (K : Fin (D₀).mesh.count) (label : ℤ × ℤ) (actuator : Fin (parameters s))
    (test : Fin 3 → Values P (CMat (d+1) (d+1))) (φ : Fin 3 → CellPoly)
    (physicalBox : ((layout₀).toLayout.mesh w).box (idx K) = (Q).mesh.box K)
    (htest : ∀ j, rowTestPolynomial (test j) w = φ j) :
    let J := idx K
    let walls : Fin 4 → Values P R0 := fun f => (layout₀).toLayout.walls.pipeMaps (wallEndpoint J f)
    rowComplexAt (actuatorColumnView (actuatorView a.actuator J label actuator) test walls) w =
      finiteActuatorRow Q K label φ actuator := by
  intro J walls
  have wallRead (f : Fin 4) : read (walls f) w =
      fun _ => CellMesh.readWall (CellCalculusRecord.project (layout₀).toLayout.walls w) (CellMesh.wall J f) := by
    change read ((layout₀).toLayout.walls.pipeMaps (wallEndpoint J f)) w = _
    rw [read_pipeMaps]
    exact congrArg (fun t : Tuple Tensor [R0] => t.get .here) (wallEndpoint_eval J f _)
  refine actuatorColumnView_packed_at a.actuator J label actuator K d w test φ walls
    rfl (fun _ => rfl) (fun j => htest j) ?_ ?_ ?_ ?_
  all_goals rw [wallRead, (layout₀).toLayout.walls_eq, ← physicalBox]; rfl

private theorem quadratureTest_at
    (base : AssemblyCellBlocks.Passes (Reduction.certificate s) (a.data w))
    (K : Fin (D₀).mesh.count) (i : Fin (v.cellPlan.rows (idx K))) :
    ∀ j : Fin 3,
      rowTestPolynomial (rowTestView (shift).rows (rowFamilyInput s a) (idx K)
        (v.rowCodeLabel s a (idx K) i) (v.rowCodeTest s a (idx K) i) j) w =
      rowTestPoly Q K ((Asm).blocks K) i j := by
  intro j
  let J := idx K
  let label := v.rowCodeLabel s a J i
  let address := v.rowCodeTest s a J i
  let test := rowTestView (shift).rows (rowFamilyInput s a) J label address
  let φ := rowTestPoly Q K ((Asm).blocks K) i
  change rowTestPolynomial (test j) w = φ j
  have hlabel : ((Asm).blocks K).rowLabel i = label := v.rowCodeLabel_eq s a w J i
  have haddress : ((Asm).blocks K).rowTest i = address := v.rowCodeTest_eq s a w J i
  have source := rowSource_native s a w v.reps B base same K
  calc
    _ = (RowFamily.decodeRows (shift).rows (read (rowFamilyInput s a) w)).testField J label address j :=
      rowTestView_at (shift).rows (rowFamilyInput s a) w J label address j
    _ = φ j := by
      rw [← source.data]
      have h := (source.test label address j).symm
      change _ = (Q).rows.testField K _ _ j
      rw [hlabel, haddress]
      exact h

set_option linter.defProp false in
private def crossQuadrature_at (bounds : CrossDegreeBounds Asm degree) (mesh : IsCellMesh (Q).mesh)
    (K : Fin (D₀).mesh.count) (i : Fin (v.cellPlan.rows (idx K)))
    (b : CellVar (Q).mesh K ((rec₀).layouts K)) :=
  let J := idx K
  let installedBounds : CrossDegreeBounds (I).Y.assembly degree := by
    simpa only [InputLayout.inputs, CoverViews.rawEntries] using bounds
  let label := v.rowCodeLabel s a J i
  let address := v.rowCodeTest s a J i
  let hlabel : ((Asm).blocks K).rowLabel i = label := v.rowCodeLabel_eq s a w J i
  let haddress : ((Asm).blocks K).rowTest i = address := v.rowCodeTest_eq s a w J i
  let box : CellBox := ((layout₀).toLayout.mesh w).box J
  let physicalBox : box = (Q).mesh.box K := (meshAt (same).symm K).1.symm
  let volume := OwnVolumeViews.fromWalls ((layout₀).toLayout.endpoints J) (radial J) (height J)
  let volumeBox : volume.box w = (Q).mesh.box K :=
    (OwnVolumeViews.fromWalls_box _ _ _ _ box ((layout₀).toLayout.endpoints_eq w J)).trans physicalBox
  let count := FiniteLayout.basisDegree shift J + 1
  let tables : EnergyLeaf.BasisTables count := basis K
  let bases : volume.bases w = tables.decode := rfl
  let valid : IsCellBox ((Q).mesh.box K) := mesh.box_valid K
  let mode : b.1.val ∈ (Q).mesh.band K ∪ (Q).mesh.resolved K :=
    Finset.mem_union_right _ b.1.property
  let coef := fun j => v.crossColumnMap_at s a degree w installedBounds K i b.1.val mode j hlabel haddress
  let physical := couplingColumnView_at (D := Q) (R := rec₀) (A := Asm) (count := count)
    bounds K i b.1 tables volume (v.crossColumnMap s a degree K i b.1.val)
    w (volumeBox.symm ▸ valid) volumeBox bases (fun j => by
      simpa only [InputLayout.inputs, CoverViews.rawEntries] using coef j) b.2
  (chargedCouplingOperand_eq (count := count) layout₀ w D₀ same K b volume
    (v.crossColumnMap s a degree J i)).trans physical

set_option maxHeartbeats 2600000 in
private theorem rowQuadrature_datum_matches
    (bounds : CrossDegreeBounds Asm degree)
    (base : AssemblyCellBlocks.Passes (Reduction.certificate s) (a.data w))
    (pass : IncludedAt w ((layout₀).toLayout.pivotBasisCertificate faces).premise
      ((layout₀).toLayout.pivotBasisCertificate faces).conclusion)
    (mesh : IsCellMesh (Q).mesh) (K : Fin (D₀).mesh.count)
    (i : Fin (v.cellPlan.rows (idx K)))
    (b : CellVar (Q).mesh K ((rec₀).layouts K)) :
    let b' := TreeRowNative.datumEquiv layout₀ w D₀ same K (chargedDatum layout₀ w D₀ same K b)
    rowComplexAt (quadratureDatum s a v radial height faces degree (idx K) i b') w =
      finiteDatumRow (D := Q) (R := rec₀) (A := Asm) bounds basis K i b (Q).azimuthOrder (Q).model.periodInverse := by
  intro b'
  let J := idx K
  let row := nativeRowShiftWitness s ⟨a.data w,base⟩
  have rowEq := nativeRowWitness_matches s a w base
  let box : CellBox := ((layout₀).toLayout.mesh w).box J
  have physicalBox : box = (Q).mesh.box K := (meshAt (same).symm K).1.symm
  have boxValid : IsCellBox box := physicalBox.symm ▸ mesh.box_valid K
  have paperAxis : ((shift).mesh.cells J).axis = decide (((Q).mesh.box K).r₁ = 0) :=
    AssemblyGamma.axis_at_native layout₀ w D₀ same K row rowEq
  have axis : box.r₁ = 0 ↔ ((shift).mesh.cells J).axis = true := by
    rw [physicalBox, paperAxis]
    simp
  let label := v.rowCodeLabel s a J i
  let address := v.rowCodeTest s a J i
  let testDegree := rowTestViewDegree (shift).rows J label address
  let test : Fin 3 → Coefficients P testDegree :=
    rowTestView (shift).rows (rowFamilyInput s a) J label address
  let φ := rowTestPoly Q K ((Asm).blocks K) i
  have hlabel : ((Asm).blocks K).rowLabel i = label := v.rowCodeLabel_eq s a w J i
  have htest (j : Fin 3) : rowTestPolynomial (test j) w = φ j :=
    quadratureTest_at s a v w base K i j
  let volume := OwnVolumeViews.fromWalls ((layout₀).toLayout.endpoints J) (radial J) (height J)
  have volumeBox : volume.box w = (Q).mesh.box K :=
    (OwnVolumeViews.fromWalls_box _ _ _ _ box ((layout₀).toLayout.endpoints_eq w J)).trans physicalBox
  let count := FiniteLayout.basisDegree shift J + 1
  let tables : EnergyLeaf.BasisTables count := basis K
  have volumeBases : volume.bases w = tables.decode := rfl
  have crossEval := crossQuadrature_at s a v radial height degree w bounds mesh K i b
  have replay := rowDatumReplay (d := testDegree) (q := degree J + degree J)
    layout₀ w D₀ same K b Asm bounds basis i volume faces test htest
    label hlabel.symm (fun mode => rowFrequencyView s a (labelTime mode)) (D₀).model.periodInverse
    (fun mode => rowFrequencyView_replay s a w v.reps B (labelTime mode))
    (v.crossColumnMap s a degree J i) axis boxValid volumeBox volumeBases pass crossEval
  have order : ProfileKey.azimuthOrder = (Q).azimuthOrder := rfl
  have period : (D₀).model.periodInverse = (Q).model.periodInverse := rfl
  have rates := congrArg₂ (finiteDatumRow (D := Q) (R := rec₀) (A := Asm) bounds basis K i b) order period
  exact replay.trans rates

theorem InputLayout.rowQuadrature_at
    (bounds : CrossDegreeBounds Asm degree)
    (base : AssemblyCellBlocks.Passes (Reduction.certificate s) (a.data w))
    (pass : IncludedAt w ((layout₀).toLayout.pivotBasisCertificate faces).premise
      ((layout₀).toLayout.pivotBasisCertificate faces).conclusion)
    (mesh : IsCellMesh (Q).mesh) :
    v.RowMapQuadratureMatches s a radial height faces degree w bounds := by
  unfold InputLayout.RowMapQuadratureMatches
  intro K x i
  change Fin (v.cellPlan.rows (idx K)) at i
  let J := TreeRowNative.nativeCell layout₀ w D₀ same K
  let j : Fin ((layout₀).rowCount J) := AssemblyGamma.nativePaperRow (l := layout₀) w D₀ same K x
  have selectedAt := quadrature_native_at s a v radial height faces degree w J i j
  have selection := nativePaperRow_read (l := layout₀) w D₀ same K x
  rw [selection] at selectedAt
  refine selectedAt.trans ?_
  clear selection selectedAt j
  rcases x with ((b | port) | (actuator | dual))
  · have selectedDatum := congrArg
      (fun u : CellCalculusRecord.Native shift (layout₀).ports (parameters s) J =>
        rowComplexAt (quadratureOperand s a v radial height faces degree J i u) w)
      (chargedDatumSelected layout₀ w D₀ same K b)
    refine selectedDatum.trans ?_
    simpa only [quadratureOperand, finiteRowFunctionalMatrix] using
      rowQuadrature_datum_matches s a v radial height faces degree w bounds base pass mesh K i b
  · simp only [paperNativeIndex, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
      quadratureOperand, finiteRowFunctionalMatrix, rowRealMap_eval, constant_eval,
      Int.cast_zero, Complex.ofReal_zero]
  · simp only [paperNativeIndex, Equiv.sumCongr_apply, Sum.map_inr, Equiv.refl_apply,
      quadratureOperand, finiteRowFunctionalMatrix]
    let box : CellBox := ((layout₀).toLayout.mesh w).box J
    have physicalBox : box = (Q).mesh.box K := (meshAt (same).symm K).1.symm
    let label := v.rowCodeLabel s a J i
    let address := v.rowCodeTest s a J i
    let test := rowTestView (shift).rows (rowFamilyInput s a) J label address
    let φ := rowTestPoly Q K ((Asm).blocks K) i
    have hlabel : ((Asm).blocks K).rowLabel i = label := v.rowCodeLabel_eq s a w J i
    have htest (j : Fin 3) : rowTestPolynomial (test j) w = φ j :=
      quadratureTest_at s a v w base K i j
    have eval := actuatorQuadrature_at s a v w K label actuator test φ physicalBox htest
    exact eval.trans (congrArg (fun mode => finiteActuatorRow Q K mode φ actuator) hlabel.symm)
  · simp only [paperNativeIndex, Equiv.sumCongr_apply, Sum.map_inr,
      Equiv.refl_apply, quadratureOperand, finiteRowFunctionalMatrix, rowRealMap_eval, constant_eval,
      Int.cast_zero, Complex.ofReal_zero]

end
end AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
