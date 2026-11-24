import Translation.TreeGaugeStaticRegions
import Translation.TreeGaugeNativePressureData
import Translation.TreeGaugeDirectionMaps
import Translation.TreeGaugeKeyGeometry
import Translation.TreeRowNativeResidual

namespace AlpogeBuckmaster.Translation.TreeGaugePhysical
open NumericalCertificates RealNode Breakdown.CertCell
open Breakdown.CellCert.CellCoordinates (SkeletonKey)
open ComplexNode (CMat CVec)
open TreeCandidate TreeCandidate.Static TreeCandidate.Program
open CellCalculusRecord (FiniteLayout Native NativeVar)
open TreeCandidateGaugeProgram (StaticViews)
open private gatherOn from Translation.TreeGaugeDirectionMaps
open private pressureCode from Translation.TreeGaugeNativePressureData
noncomputable section

variable {shift : RowShift.Layout n} {l : FiniteLayout P shift k}
  {p : Static.Plan l} {q : KeyTable P shift p.keys}

private def sourceMode : KeySource P shift → Option ℤ
  | .datum _ a => match a.2 with
    | .inr (.inr (.inl b)) => some b.1
    | .inr (.inr (.inr (.inl b))) => some b.1
    | .inr (.inr (.inr (.inr (.inl b)))) => some b.1
    | .inr (.inr (.inr (.inr (.inr (.inl b))))) => some b.1
    | .inr (.inr (.inr (.inr (.inr (.inr (.inl _)))))) => some 0
    | _ => none
  | .velocity mode .. | .gradient mode .. | .pressure mode .. | .corner mode .. => some mode
  | .stream _ => some 0
  | .privateKey => none

private def pressureDatum {P : TensorTy} (a : Σ K, NativeVar shift K) : Bool :=
  (((pressureCode (KeySource.datum (P := P) a.1 a.2)).map fun b => decide (b.1 = 0)).getD false)

private def nativeGeometry (K : Fin n) (a : NativeVar shift K) :
    GeometrySource P :=
  let walls := l.toLayout.endpoints K
  let axis := (shift.mesh.cells K).axis
  match a.2 with
  | .inr (.inr (.inl b)) => .side walls (CellCalculusLayout.sideTag axis b.2.1)
  | .inr (.inr (.inr (.inl b))) => .side walls (CellCalculusLayout.sideTag axis b.2.1)
  | .inr (.inr (.inr (.inr (.inl b)))) => .side walls (CellCalculusLayout.sideTag axis b.2.1)
  | .inr (.inr (.inr (.inr (.inr (.inl b))))) =>
      .point walls (decide ((CellCalculusLayout.cornerTag axis b.2.1).1 ≠ 0)) true
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl b)))))) =>
      .point walls (decide ((CellCalculusLayout.cornerTag axis b).1 ≠ 0)) false
  | _ => .private_

/-- Only the finite native index orders and the shared dictionary basis
views are chosen here. All gauge query addresses follow from the plans. -/
structure NativeLayout (p : Static.Plan l) (q : KeyTable P shift p.keys) where
  basis : BasisSources q
  address : ∀ K, NativeVar shift K → Fin p.keys
  variableCount : Fin n → ℕ
  variableRow : ∀ K, NativeVar shift K ≃ Fin (variableCount K)
  pressureRows : ℕ
  pressureRow : {a : Σ K, NativeVar shift K // pressureDatum (P := P) a = true} ≃ Fin pressureRows
  skeletonRows : ℕ
  skeletonRow : (Σ K, NativeVar shift K) ≃ Fin skeletonRows

variable (a : NativeLayout p q)

private def datumAddress (K : Fin n) (v : NativeVar shift K) : Address p.keys :=
  (v.1.1,some (a.address K v))

private def fullAddress (i : Fin l.embeddingCount) : Address p.keys :=
  match l.embeddingRow.symm i with
  | ⟨K,.inl (.inl d)⟩ => datumAddress a K d
  | _ => (0,none)

private def slavedAddress (i : Fin p.slaved) : Address p.keys :=
  match p.evalCell i, p.evalKappa i with
  | some ⟨K,d⟩, _ => datumAddress a K d
  | none, some _ => (0,none)
  | none, none => ((p.slavedKey i).map fun pr => (pr.1,some pr.2)).getD (0,none)

private def incAddress (i : Fin p.gaugeClasses) : Address p.keys :=
  (p.gauge.labels i,some (p.gauge.deleted i))

private def coverAddress (i : Fin a.pressureRows) : Address p.keys :=
  let e := (a.pressureRow.symm i).val
  datumAddress a e.1 e.2

private def geometry (i : Fin a.skeletonRows) : GeometrySource P :=
  let e := a.skeletonRow.symm i
  nativeGeometry (l := l) e.1 e.2

private def deletedCode (K : Fin n) (i : Fin (a.variableCount K)) : ℤ :=
  let b := (a.variableRow K).symm i
  if ∃ j, p.gauge.labels j = b.1.1 ∧ p.gauge.deleted j = a.address K b then 1 else 0

private def codeOK : Bool :=
  TreeGauge.codesPass p.gauge (fun i => active q (0,some i))

private def modeOK : Bool :=
  TreeGauge.modesPass
    (fun i => (p.evalCell i).isNone && (p.evalKappa i).isNone && (p.slavedKey i).isSome)
    (fun i => ((p.slavedKey i).map fun pr => pr.1.1).getD 0)
    (fun i => (p.slavedKey i).bind fun pr => sourceMode (q.dictionary pr.2))

private def fullQueries (columns : DatumColumns P shift) (tree : Values P p.Data) :=
  a.basis.queriesUsing columns tree (fullAddress a)

private def slavedQueries (columns : DatumColumns P shift) (tree : Values P p.Data) :=
  a.basis.queriesUsing columns tree (slavedAddress a)

private def incidenceQueries (columns : DatumColumns P shift) (tree : Values P p.Data) :=
  a.basis.queriesUsing columns tree (incAddress (p := p))

private def coverQueries (columns : DatumColumns P shift) (tree : Values P p.Data) :=
  a.basis.queriesUsing columns tree (coverAddress a)

private def fullDirections (columns : DatumColumns P shift) (tree : Values P p.Data) :=
  (fullQueries a columns tree).complexDirection tree p.gauge p.ends

private def slavedDirections (columns : DatumColumns P shift) (tree : Values P p.Data) :=
  (slavedQueries a columns tree).complexDirection tree p.gauge p.ends

/-- Compile the gauge residuals using the exact native embedding, form,
pressure and key addresses on the common tensor. -/
def NativeLayout.viewsUsing (columns : DatumColumns P shift) (tree : Values P p.Data) :
    StaticViews P n p.width p.slaved p.gaugeClasses l.patchCount a.pressureRows a.skeletonRows
      l.rowCount a.variableCount (fun j => (l.patch j).dataCount) where
  cell := l.cellForm
  direction K := gatherOn tree (fullDirections a columns tree)
    (fun i => l.embeddingRow ⟨K,(l.cellRow K).symm i⟩) id
  credit j := gatherOn tree (fullDirections a columns tree)
    (fun i => l.embeddingRow ⟨l.creditOwner j i,.inl (.inl (l.creditCoord j i))⟩) id
  rowVec K := TreeRowNative.packedRows p tree K (a.variableRow K).symm
  variableDirection K := gatherOn tree (fullDirections a columns tree)
    (fun i => l.embeddingRow ⟨K,.inl (.inl ((a.variableRow K).symm i))⟩) id
  deleted K := tree.pipeMaps (Packed.intVector (deletedCode a K))
  imag := tree.pipeMaps (Packed.intVector (fun i => if p.evalImag i then 1 else 0))
  slavedDirection := slavedDirections a columns tree
  conjugateDirection := gatherOn tree (slavedDirections a columns tree) id p.gauge.conjugate
  incidenceDirection := (incidenceQueries a columns tree).direction tree p.gauge p.ends
  incidenceWeight := (incidenceQueries a columns tree).input.top
  incidence := incidenceMap tree p.gauge
  coverDirection := (coverQueries a columns tree).direction tree p.gauge p.ends
  coverMoment := (coverQueries a columns tree).input.unit
  geometryStrict := tree.pipeMaps (Packed.intVector (fun i => if (geometry a i).strict then 1 else 0))
  geometryCoordinate := stackScalars (fun i => (geometry a i).coordinate)
  codeValid := codeOK (p := p) (q := q)
  modeValid := modeOK (p := p) (q := q)

def NativeLayout.regionsUsing (columns : DatumColumns P shift) (tree : Values P p.Data) : List (Region P (Tests p.width)) :=
  (a.viewsUsing columns tree).regions ++ a.basis.regionsUsing columns

def NativeLayout.certificateUsing (columns : DatumColumns P shift) (tree : Values P p.Data) : Certificate P (Tests p.width) :=
  Program.certificate (a.regionsUsing columns tree)

end
end AlpogeBuckmaster.Translation.TreeGaugePhysical
