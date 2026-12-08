import Translation.TreeRowNativeFace
import Translation.TreeRowNativePartChecks

namespace AlpogeBuckmaster.Translation.TreeRowNative

open NumericalCertificates RealNode Breakdown.CertCell Assembly
open Breakdown.CellCert.CellCoordinates (SkeletonKey)
open CellCalculusRecord (FiniteLayout)
open TreeCandidate.Program TreeCandidate.Static CellReductionCredit
open private sideField from Translation.TreeRowReasonDictionary
noncomputable section

variable {shift : RowShift.Layout n} {l : FiniteLayout Q shift k}

private def endRadius (face : TensorMap [P] [R0,R0,R0,R0]) (radial : Bool) (e : Fin 2) :
    ScalarMap P :=
  boxAt face (if radial then 0 else if e = 0 then 2 else 3)

private def endHeight (face : TensorMap [P] [R0,R0,R0,R0]) (radial : Bool) (e : Fin 2) :
    ScalarMap P :=
  boxAt face (if radial then if e = 0 then 2 else 3 else 0)

private theorem endRadius_at (cell : Values P Q) (v : Tensor P) (K : Fin n) (tag : Fin 4) (e : Fin 2) :
    scalarAt (endRadius (faceOn (l := l) cell K tag) (decide (tag.val < 2)) e) v =
      (streamEnds (readFace (l := l) cell v K tag) e).1 := by
  by_cases h : tag.val < 2 <;> fin_cases e <;>
    simp [endRadius, faceOn_scalar, streamEnds, readFace, CellCalculusLayout.face, h]

private theorem endHeight_at (cell : Values P Q) (v : Tensor P) (K : Fin n) (tag : Fin 4) (e : Fin 2) :
    scalarAt (endHeight (faceOn (l := l) cell K tag) (decide (tag.val < 2)) e) v =
      (streamEnds (readFace (l := l) cell v K tag) e).2 := by
  by_cases h : tag.val < 2 <;> fin_cases e <;>
    simp [endHeight, faceOn_scalar, streamEnds, readFace, CellCalculusLayout.face, h]

/-- Compare the actual dictionary entry with the stream key of the selected physical endpoint. -/
def streamRegions (cols : KeyColumns P) (face : TensorMap [P] [R0,R0,R0,R0])
    (radial : Bool) (e : Fin 2) : List (Region P (Tests width)) :=
  [scalarEqual (cols .kind) (constant 4), scalarEqual (cols .lower) (endRadius face radial e),
    scalarEqual (cols .level) (endHeight face radial e)]

theorem streamRegions_sound (cols : KeyColumns P) (cell : Values P Q) (v : Tensor P)
    (K : Fin n) (tag : Fin 4) (e : Fin 2) (q : SkeletonKey) (matched : cols.Matches v q)
    (pass : ∀ r ∈ streamRegions (width := width) cols (faceOn (l := l) cell K tag)
      (decide (tag.val < 2)) e, ∀ ε > 0, r.Mem v (tests (fun _ => 0) ε)) :
    q = .stream (streamEnds (readFace (l := l) cell v K tag) e) := by
  have kind : KeyColumn.kind.read q = 4 := by
    have h := scalarEqual_of_mem (cols .kind) (constant 4) v (pass _ (by simp [streamRegions]))
    simpa only [matched .kind, constant_eval, Int.cast_ofNat] using h
  let f := faceOn (l := l) cell K tag
  let radial := decide (tag.val < 2)
  have r := scalarEqual_of_mem (cols .lower) (endRadius f radial e) v
    (pass _ (by simp [streamRegions, f, radial]))
  have z := scalarEqual_of_mem (cols .level) (endHeight f radial e) v
    (pass _ (by simp [streamRegions, f, radial]))
  change scalarAt (cols .lower) v = scalarAt (endRadius (faceOn (l := l) cell K tag) (decide (tag.val < 2)) e) v at r
  change scalarAt (cols .level) v = scalarAt (endHeight (faceOn (l := l) cell K tag) (decide (tag.val < 2)) e) v at z
  rw [matched .lower, endRadius_at] at r
  rw [matched .level, endHeight_at] at z
  cases q <;> norm_num [KeyColumn.read, KeyColumn.field, TreeRowReason.KeyField.read, sideField] at kind
  exact congrArg SkeletonKey.stream (Prod.ext r z)

end
end AlpogeBuckmaster.Translation.TreeRowNative
