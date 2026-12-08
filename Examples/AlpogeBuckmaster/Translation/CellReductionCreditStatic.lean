import Translation.CellReductionCreditStaticPlan
import Translation.CellReductionCreditDatumAxes
import Translation.CellCalculusRecordCreditIndices
import Translation.TreeCandidateStaticCompiler

namespace AlpogeBuckmaster.Translation.CellReductionCredit
open NumericalCertificates RealNode EnergyLeaf Breakdown.CertCell
open Breakdown.CellCert.CellAnalysis Breakdown.CellCert.CellFormula
open CellCalculusRecord (FiniteLayout NativeVar project decodeCreditCoord)
open TreeCandidate.Packed (creditIndex creditPatchWithPins_at)
open private owner from Translation.CellReductionCreditNativeRecord
open private rawOwner rawLabel rawMode rawSource rawTarget datumID from Translation.CellReductionCreditStaticPlan
noncomputable section

variable {Q : TensorTy} {shift : RowShift.Layout n}
variable {l : FiniteLayout Q shift k}

private theorem resolvedAt {M N : CellMesh} (same : M = N) (i : Fin N.count) :
    N.resolved i = M.resolved (i.cast (congrArg CellMesh.count same).symm) := by
  subst N
  rfl

private theorem resolvedCast_val {S T : Finset (ℤ × ℤ)} (same : S = T) (i : S) :
    (cast (congrArg (fun U : Finset (ℤ × ℤ) => ↥U) same) i : T).val = i.val := by
  subst T
  rfl

private theorem creditSigmaFields {S T : Finset (ℤ × ℤ)} (same : S = T)
    (g : S → Type) (f : T → Type)
    (shape : (fun i : S => f (cast (congrArg (fun U : Finset (ℤ × ℤ) => ↥U) same) i)) = g)
    (a : Σ i : S, g i) (b : Σ i : T, f i) (matched : HEq a b) :
    a.1.val = b.1.val ∧ HEq a.2 b.2 := by
  subst T
  have h : f = g := shape
  subst g
  cases eq_of_heq matched
  exact ⟨rfl, HEq.rfl⟩

private theorem retargetAxes (s : RowShift.Layout n) (u v : Tensor (RowShift.Data s))
    {T : DatumAxes} {K J : Fin n} {i ι : ℤ × ℤ}
    (shape : T = DatumAxes.ofLayout (CellCalculusLayout.layout s u K i))
    (owner : K = J) (label : i = ι) :
    T = DatumAxes.ofLayout (CellCalculusLayout.layout s v J ι) := by
  subst J ι
  exact shape.trans (layoutAxes s u v K i)

private theorem modeCast_val {a b : DatumAxes} (h : a = b) (x : b.modes) :
    ((cast (congrArg (fun S : DatumAxes => ↥S.modes) h).symm x : a.modes) : ℤ) = x.val := by
  subst b
  rfl

private theorem sideCastHEq {a b : DatumAxes} (h : a = b) (x : b.modes)
    (f : Fin b.sideCount) (e : Fin (b.sideDegree+2)) :
    HEq (show a.Datum from CellDatum.sideVelocity
      (cast (congrArg (fun S : DatumAxes => ↥S.modes) h).symm x)
      (f.cast (congrArg DatumAxes.sideCount h).symm) 2
      (e.cast (congrArg (fun S : DatumAxes => S.sideDegree+2) h).symm))
      (show b.Datum from CellDatum.sideVelocity x f 2 e) := by
  subst b
  rfl

private def chooseNative (A : StaticDatum l j r)
    (L : CellLayout) (x : L.Datum) (m : ℕ) (label : ℤ × ℤ) (id : L.Datum ↪ ℤ)
    (azimuth : m = shift.rows.azimuthOrder)
    (nativeLabel : label = rawLabel l j r)
    (axes : DatumAxes.ofLayout L = DatumAxes.ofLayout (rawLayout l j r))
    (hTarget : HEq x (rawTarget l j r)) :
    { b : DatumChoice A.native L x m label id // b.face.val = A.face.val } := by
  let src : L.modes := cast (congrArg (fun S : DatumAxes => ↥S.modes) axes).symm (rawMode l j r)
  let f : Fin L.segCount := A.face.cast (congrArg DatumAxes.sideCount axes).symm
  let e : Fin (L.degSide+2) := A.test.cast (congrArg (fun S : DatumAxes => S.sideDegree+2) axes).symm
  have hSource : HEq (show L.Datum from CellDatum.sideVelocity src f 2 e) (rawSource A) :=
    sideCastHEq axes (rawMode l j r) A.face A.test
  refine ⟨⟨src,f,e,rfl,?_,?_,?_⟩,rfl⟩
  · change decide (labelHarmonic shift.rows.azimuthOrder (rawLabel l j r) = (l.patch j).label) =
      decide (labelHarmonic m label = (l.patch j).label)
    rw [azimuth, nativeLabel]
  · change true = decide (src.val = label.1)
    have src_eq : src.val = label.1 :=
      (modeCast_val axes (rawMode l j r)).trans (congrArg Prod.fst nativeLabel.symm)
    exact (decide_eq_true src_eq).symm
  · change decide (datumID l j r (rawTarget l j r) = datumID l j r (rawSource A)) =
      decide (id x = id (CellDatum.sideVelocity src f 2 e))
    exact decide_eq_decide.mpr ((datumID l j r).injective.eq_iff.trans
      ((Iff.of_eq (Lean.Grind.heq_congr hTarget hSource)).symm.trans id.injective.eq_iff.symm))

private theorem actualAxes (l : FiniteLayout Q shift k) (w : Tensor Q)
    (D : CellLayerData k C nE nM) (same : l.toLayout.mesh w = D.mesh)
    (j : Fin (l.decodeWithPins w D same).creditCount)
    (r : Fin ((l.decodeWithPins w D same).creditPatch j).dataCount) :
    let R := l.decodeWithPins w D same
    let i := creditIndex l w D same j
    let u := r.cast (congrArg Bridge.CreditPatch.dataCount (creditPatchWithPins_at l w D same j))
    (R.creditCoord j r).1.1 = rawLabel l i u →
    DatumAxes.ofLayout (CreditEval.datumLayout R j r) = DatumAxes.ofLayout (rawLayout l i u) := by
  let R := l.decodeWithPins w D same
  let i := creditIndex l w D same j
  let u := r.cast (congrArg Bridge.CreditPatch.dataCount (creditPatchWithPins_at l w D same j))
  change (R.creditCoord j r).1.1 = rawLabel l i u → _
  intro label
  exact retargetAxes shift (l.toLayout.rowData w) (fun _ => 0)
    (T := DatumAxes.ofLayout (CreditEval.datumLayout R j r))
    (K := owner l w D same j r) (J := rawOwner l i u)
    (i := (R.creditCoord j r).1.1) (ι := rawLabel l i u)
    (congrArg DatumAxes.ofLayout (nativeDatumLayout l w D same j r)) rfl label

section
attribute [local irreducible] CellCalculusRecord.project CellCalculusLayout.intervalCoef
set_option allowUnsafeReducibility true in
attribute [local reducible] FiniteLayout.withCharges FiniteLayout.decodeWithPins FiniteLayout.decode
  FiniteLayout.fields CellCalculusRecord.Fields.toPaper CellCalculusRecord.withPinProfiles
  creditIndex Fin.cast

set_option maxHeartbeats 700000 in
private theorem coordinatesAligned (l : FiniteLayout Q shift k) (w : Tensor Q)
    (D : CellLayerData k C nE nM) (same : l.toLayout.mesh w = D.mesh)
    (j : Fin (l.decodeWithPins w D same).creditCount)
    (r : Fin ((l.decodeWithPins w D same).creditPatch j).dataCount) :
    let R := l.decodeWithPins w D same
    let jp := creditIndex l w D same j
    let rp := r.cast (congrArg Bridge.CreditPatch.dataCount (creditPatchWithPins_at l w D same j))
    (R.creditCoord j r).1.1 = rawLabel l jp rp ∧ HEq (R.creditCoord j r).2 (rawTarget l jp rp) := by
  let D' := l.withCharges w D same
  let R := l.decodeWithPins w D same
  let jp := creditIndex l w D same j
  let rp := r.cast (congrArg Bridge.CreditPatch.dataCount (creditPatchWithPins_at l w D same j))
  let J := R.creditOwner j r
  let K := l.creditOwner jp rp
  let S := D'.mesh.resolved J
  let T := (shift.mesh.cells K).resolved
  have owner := CellCalculusRecord.decodeCreditOwner l w D same j r
  have resolved : S = T :=
    (resolvedAt (M := l.toLayout.mesh w) (N := D'.mesh) same J).trans
      (congrArg (l.toLayout.mesh w).resolved owner)
  have layouts : R.layouts J = l.toLayout.layouts w K :=
    ((l.fields w D same).toPaper_at D' same J).1.trans
      (congrArg (l.toLayout.layouts w) owner)
  let paper : S → Type := fun i => ((R.layouts J).layout i.val).Datum
  let native : T → Type := fun i =>
    (CellCalculusLayout.layout shift (fun _ => 0) K i.val).Datum
  have shape : (fun i : S => native
      (cast (congrArg (fun U : Finset (ℤ × ℤ) => ↥U) resolved) i)) = paper := by
    funext i
    dsimp only [native, paper]
    rw [resolvedCast_val resolved i, layouts]
    exact congrArg DatumAxes.Datum (layoutAxes shift (fun _ => 0) (l.toLayout.rowData w) K i.val)
  have reading := decodeCreditCoord l w D same j r
  have matched := reading.trans (cast_heq (l.toLayout.cellVar_eq w K).symm (l.creditCoord jp rp))
  have aligned := creditSigmaFields resolved paper native shape
    (R.creditCoord j r) (l.creditCoord jp rp) matched
  simpa only [rawLabel, rawTarget] using aligned

set_option maxHeartbeats 700000 in
/-- The typed side, test and mode choices use only the finite metadata of the
same layout. Their coordinate comparison is independent of the tree matrix. -/
def StaticProgram.choices (a : StaticProgram l t g) (w : Tensor Q)
    (D : CellLayerData k C nE nM) (same : l.toLayout.mesh w = D.mesh)
    (azimuth : D.azimuthOrder = shift.rows.azimuthOrder)
    (s : TreeCandidate.Layout (l.decodeWithPins w D same)) (d : TreeCandidate.Tables s) :
    a.native.Choices w D same s d := by
  let R := l.decodeWithPins w D same
  intro j r
  let jp := creditIndex l w D same j
  let rp := r.cast (congrArg Bridge.CreditPatch.dataCount (creditPatchWithPins_at l w D same j))
  let A := a.datum jp rp
  let L := CreditEval.datumLayout R j r
  let target : L.Datum := (R.creditCoord j r).2
  let label := (R.creditCoord j r).1.1
  let id : L.Datum ↪ ℤ := CreditEval.leafDatumId (R := R) (TreeCandidate.leafLayout (R := R) s d)
    (R.creditOwner j r) (R.creditCoord j r).1
  obtain ⟨nativeLabel, hTarget⟩ := coordinatesAligned l w D same j r
  have axes := actualAxes l w D same j r nativeLabel
  let b := chooseNative A L target D.azimuthOrder label id azimuth nativeLabel axes hTarget
  dsimp only [StaticProgram.native]
  refine ⟨b.val, ?_⟩
  apply Fin.ext
  let axis := (shift.mesh.cells (l.creditOwner jp rp)).axis
  change (if axis then b.val.face.val + 1 else b.val.face.val) =
    (if axis then A.face.val + 1 else A.face.val)
  rw [b.property]

end

/-- Reuse the same static tree, row mesh, and witness projections in the
paper-facing credit checks. -/
def StaticProgram.checkedTree (a : StaticProgram l t g) (p : TreeCandidate.Static.Plan l)
    (cellView : TensorMap [P] [Q]) (treeView : TensorMap [P] [p.Data])
    (base : Certificate P ts) (w : (a.withParent cellView base).witness)
    (D : CellLayerData k C nE nM) (same : l.toLayout.mesh (project cellView w.val) = D.mesh)
    (azimuth : D.azimuthOrder = shift.rows.azimuthOrder)
    (keys : p.KeyValues) (mesh : IsCellMesh D.mesh) :
    let u := project cellView w.val
    let s := p.realize u D same keys
    let c := p.codes u D same keys
    AlpogeBuckmaster.Translation.CellHypothesis.CreditChecks s (TreeCandidate.Packed.tables s c (project treeView w.val)) := by
  let u := project cellView w.val
  let v := a.creditWitness cellView base w
  let s := p.realize u D same keys
  let c := p.codes u D same keys
  let d := TreeCandidate.Packed.tables s c (project treeView w.val)
  have boxes : ∀ K, IsCellBox ((l.toLayout.mesh u).box K) :=
    Eq.mp (congrArg (fun M : CellMesh => ∀ K, IsCellBox (M.box K)) same.symm) mesh.box_valid
  exact a.native.program.checked (a.native.creditWitness v) D same s d
    (a.native.links v D same s d boxes (a.choices u D same azimuth s d))

end
end AlpogeBuckmaster.Translation.CellReductionCredit
