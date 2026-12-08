import Translation.RowPositivity
import Translation.TreeCandidateProgramTools

namespace AlpogeBuckmaster.Translation.AssemblyEntryChecksNative

open NumericalCertificates RealNode ComplexNode TreeCandidate.Program
open Breakdown.CertCell
noncomputable section

/-- The canonical input of the row Gram kernel is the exact native row
coefficient block and its four packed physical wall endpoints. -/
def rowBlockGram (s : RowFamily.Layout n) (b : RowFamily.BlockId s) :
    Values (RowFamily.Data s) (CMat (RowFamily.block s b).tests (RowFamily.block s b).tests) :=
  let B := RowFamily.block s b
  let input : TensorMap [RowFamily.Data s]
      [CellRows.Coeff B.tests B.degree,R0,R0,R0,R0] :=
    tensorMap [w] =>
      letTensor a : CellRows.Coeff B.tests B.degree :=
        CellRows.coefficientsAt B.tests B.degree (RowFamily.blockOffset s b + 1) w;
      letTensor lo : R0 := CellRows.endpoint w (CellMesh.wall B.cell 0);
      letTensor hi : R0 := CellRows.endpoint w (CellMesh.wall B.cell 1);
      letTensor bottom : R0 := CellRows.endpoint w (CellMesh.wall B.cell 2);
      letTensor top : R0 := CellRows.endpoint w (CellMesh.wall B.cell 3);
      yieldTensors [a,lo,hi,bottom,top]
  input.pipeMaps (CellPolynomials.testBlockMatrix B.tests B.degree B.degree)

theorem rowBlockGram_eval (s : RowFamily.Layout n) (b : RowFamily.BlockId s) (w : Tensor (RowFamily.Data s)) :
    read (rowBlockGram s b) w = RowFamily.gramTensor s w b := by
  unfold TreeCandidate.Program.read rowBlockGram
  rw [TensorMap.pipeMaps_eval]
  simp only [RowFamily.gramTensor, CellMesh.decodeBox, RowFamily.meshData_wall]
  rfl

/-- The same native coefficient block also provides the denominator used by
the unscaled row Gram. Missing signed labels read the decoder's zero default. -/
def testWeight (s : RowFamily.Layout n) (K : Fin n) (ι : ℤ × ℤ) :
    Values (RowFamily.Data s) R0 :=
  match RowFamily.findBlock s K ι with
  | some b =>
    tensorMap [w] =>
      letTensor value : R0 := CellRows.endpoint w (RowFamily.blockOffset s b);
      yieldTensors [value]
  | none =>
    tensorMap [_w] =>
      letTensor value : R0 := ∑ᵀ over [] => 0;
      yieldTensors [value]

theorem testWeight_eval (s : RowFamily.Layout n) (K : Fin n) (ι : ℤ × ℤ)
    (w : Tensor (RowFamily.Data s)) (o : Coord []) :
    read (testWeight s K ι) w o = (RowFamily.decodeRows s w).testWeight K ι := by
  have coord : o = (fun j => j.elim0) := by funext j; exact j.elim0
  rw [coord]
  cases hb : RowFamily.findBlock s K ι <;>
    simp only [testWeight, RowFamily.decodeRows, hb, Option.map_none, Option.getD_none,
      Option.map_some, Option.getD_some] <;> rfl

/-- Reversing a tested label transposes its finite Gram matrix. Both signs
therefore use one packed coefficient block. -/
theorem signedGram_entry (s : RowFamily.Layout n) (w : Tensor (RowFamily.Data s))
    (K : Fin n) (ι : ℤ × ℤ) (i j : Fin ((RowFamily.decodeRows s w).testCount K ι)) :
    let rows := RowFamily.decodeRows s w
    let box := CellMesh.decodeBox (RowFamily.meshData s w)
    let h := (RowFamily.signed_weight_count s w K ι).2
    rows.testBlockMatrix box K (-ι) (i.cast h.symm) (j.cast h.symm) =
      rows.testBlockMatrix box K ι j i := by
  intro rows box h
  unfold RowValues.testBlockMatrix
  simp only [Fin.val_cast]
  apply MeasureTheory.integral_congr_ae
  filter_upwards [] with x
  simp only [rows, box, RowFamily.tests_conj]
  apply congrArg (fun z : ℂ => (x.1 : ℂ) * z)
  apply Finset.sum_congr rfl
  intro c _
  change star _ * star (star _) = _ * star _
  rw [star_star, mul_comm]

private theorem blockSignedCount (s : RowFamily.Layout n) (w : (RowFamily.certificate s).witness)
    (b : RowFamily.BlockId s) (opposite : Bool) :
    let B := RowFamily.block s b
    (RowFamily.decodeRows s w.val).testCount B.cell (if opposite then -B.label else B.label) = B.tests := by
  intro B
  cases opposite
  · exact RowFamily.representative_count s w b
  · exact (RowFamily.signed_weight_count s w.val B.cell B.label).2.trans
      (RowFamily.representative_count s w b)

theorem signedRowBlockGram_eval (s : RowFamily.Layout n) (w : (RowFamily.certificate s).witness)
    (b : RowFamily.BlockId s) (i j : Fin (RowFamily.block s b).tests) (opposite : Bool) :
    let B := RowFamily.block s b
    let rows := RowFamily.decodeRows s w.val
    let box := CellMesh.decodeBox (RowFamily.meshData s w.val)
    let label := if opposite then -B.label else B.label
    let h : rows.testCount B.cell label = B.tests := blockSignedCount s w b opposite
    read (rowBlockGram s b) w.val (if opposite then pairCoord j i else pairCoord i j) =
      rows.testBlockMatrix box B.cell label (i.cast h.symm) (j.cast h.symm) := by
  intro B rows box label h
  rw [rowBlockGram_eval]
  cases opposite with
  | false => exact RowFamily.representative_gram s w b i j
  | true =>
    have eq := signedGram_entry s w.val B.cell B.label
      (i.cast (RowFamily.representative_count s w b).symm)
      (j.cast (RowFamily.representative_count s w b).symm)
    exact (RowFamily.representative_gram s w b j i).trans eq.symm

end
end AlpogeBuckmaster.Translation.AssemblyEntryChecksNative
