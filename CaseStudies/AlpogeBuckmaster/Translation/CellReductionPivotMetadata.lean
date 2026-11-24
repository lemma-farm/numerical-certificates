import Translation.CellReductionPivotRows

namespace AlpogeBuckmaster.Translation.CellReductionPivot
open NumericalCertificates
open ComplexNode (CMat)
open CellReductionCredit (ScalarMap)
open Breakdown.CellCert.CellAnalysis Breakdown.CellCert.CellFormula
open private rowMap nativeDatumDecidable nativeZeroMode sumMatrices singletonMatrix stream from Translation.CellReductionPivotRows
noncomputable section

/-- The relation program uses discrete geometry and reads all numerical
coefficients through tensor maps. Remove the unused analytic fields. -/
def metadata (L : CellLayout) : CellLayout :=
  let zeroFace : FaceSegment := ⟨false,0,0,0,0,fun _ _ => 0⟩
  { L with
    box := ⟨0,0,0,0⟩
    bases := ⟨fun _ _ => 0,fun _ _ => 0⟩
    segment := fun _ => zeroFace
    presSegment := fun _ => zeroFace
    corner := fun _ => (0,0)
    cornerOther := fun _ => (0,0)
    gauge := zeroFace }

def RowMaps.metadata (a : RowMaps P L) : RowMaps P (metadata L) :=
  ⟨a.axis,a.radial,a.turn,a.radialStiff,a.heightStiff,a.radialShift,a.radialBoundary,
    a.heightBoundary,a.radialMoment,a.heightMoment,a.radialDerivative,a.heightDerivative,
    a.axisBoundary,a.axisStiff,a.axisMoment,a.faceLevel,a.faceCoef,a.facePair⟩

/-- Only the selected rows and columns enter the emitted matrix. -/
def blockFromIndices {L : CellLayout} (a : RowMaps P L) {d : ℕ}
    (rel : Fin d → L.RelIndex) (cols : Fin d → L.Datum) : TensorMap [P] [CMat d d] :=
  sumMatrices <| List.ofFn fun i : Fin d => sumMatrices <| List.ofFn fun j : Fin d =>
    let x := @rowMap P L (nativeDatumDecidable L) a (cols j) (rel i)
    (x.1.pairMaps x.2).pipeMaps (singletonMatrix i j)

theorem blockMap_fromIndices (a : RowMaps P L) (p : CellParam.Selection L d) :
    a.blockMap p = blockFromIndices a p.selection p.solved := rfl

set_option maxHeartbeats 650000 in
private theorem rowMap_metadata (a : RowMaps P L) (ρ : L.RelIndex) (d : L.Datum) :
    @rowMap P L (nativeDatumDecidable L) a d ρ =
      @rowMap P (metadata L) (nativeDatumDecidable (metadata L)) a.metadata d ρ := by
  have zero : nativeZeroMode (metadata L) = nativeZeroMode L := rfl
  rcases ρ with x | x | x | x | x | x | x | x | x | x
  · rfl
  · rfl
  · rfl
  · rfl
  · simp only [rowMap, zero]
    cases nativeZeroMode L <;> rfl
  · rfl
  · rfl
  · simp only [rowMap, zero]
    cases nativeZeroMode L <;> rfl
  · simp only [rowMap, zero]
    cases nativeZeroMode L with
    | none => rfl
    | some _ =>
      have ends (e : Fin 2) : (metadata L).segEnd x e = L.segEnd x e := rfl
      have stable (q : Option (Fin L.cornerCount)) :
          @stream P (metadata L) (nativeDatumDecidable (metadata L)) d q =
          @stream P L (nativeDatumDecidable L) d q := by
        cases q <;> rfl
      simp only [ends, stable, RowMaps.metadata]
      split_ifs
      all_goals rfl
  · rfl

theorem blockFromIndices_metadata (a : RowMaps P L)
    (rel : Fin d → L.RelIndex) (cols : Fin d → L.Datum) :
    blockFromIndices a rel cols = blockFromIndices a.metadata rel cols := by
  let emit (f : Fin d → Fin d → ScalarMap P × ScalarMap P) : TensorMap [P] [CMat d d] :=
    sumMatrices <| List.ofFn fun i : Fin d => sumMatrices <| List.ofFn fun j : Fin d =>
      let x := f i j
      (x.1.pairMaps x.2).pipeMaps (singletonMatrix i j)
  change emit (fun i j => @rowMap P L (nativeDatumDecidable L) a (cols j) (rel i)) =
    emit (fun i j => @rowMap P (metadata L) (nativeDatumDecidable (metadata L)) a.metadata (cols j) (rel i))
  exact congrArg emit (funext fun i => funext fun j => rowMap_metadata a (rel i) (cols j))

end
end AlpogeBuckmaster.Translation.CellReductionPivot
