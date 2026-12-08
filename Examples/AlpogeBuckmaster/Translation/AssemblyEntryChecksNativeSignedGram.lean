import Translation.AssemblyEntryChecksNativeGramGrid

namespace AlpogeBuckmaster.Translation.AssemblyEntryChecksNative

open NumericalCertificates RealNode ComplexNode TreeCandidate.Program
open Breakdown.CertCell
open CellPolynomials (C0)
open private findBlock_spec from Translation.RowValues
noncomputable section

def zeroComplex : Values P C0 :=
  tensorMap [_w] =>
    letTensor z : C0 := ∑ᵀ over [] => 0;
    yieldTensors [z]

/-- One entry of a row Gram in the assembly's explicit row order.
Off-label entries are zero, and an opposite label reads the transposed block. -/
def signedGramEntry (s : RowFamily.Layout n) (K : Fin n) (left right : (ℤ × ℤ) × ℕ) :
    Values (RowFamily.Data s) C0 :=
  if left.1 = right.1 then
    match RowFamily.findBlock s K left.1 with
    | none => zeroComplex
    | some b =>
      let B := RowFamily.block s b
      if hi : left.2 < B.tests then
        if hj : right.2 < B.tests then
          (rowBlockGram s b).pipeMaps
            (if left.1 = B.label then complexEntry ⟨left.2,hi⟩ ⟨right.2,hj⟩
             else complexEntry ⟨right.2,hj⟩ ⟨left.2,hi⟩)
        else zeroComplex
      else zeroComplex
  else zeroComplex

set_option maxHeartbeats 550000 in
theorem signedGramEntry_eval (s : RowFamily.Layout n) (K : Fin n)
    (left right : (ℤ × ℤ) × ℕ) (w : (RowFamily.certificate s).witness)
    (hl : left.2 < (RowFamily.decodeRows s w.val).testCount K left.1)
    (hr : right.2 < (RowFamily.decodeRows s w.val).testCount K right.1) (o : Coord []) :
    read (signedGramEntry s K left right) w.val o =
      if eq : left.1 = right.1 then (RowFamily.decodeRows s w.val).testBlockMatrix
        (CellMesh.decodeBox (RowFamily.meshData s w.val)) K left.1
        ⟨left.2, hl⟩ ⟨right.2, eq.symm ▸ hr⟩
      else 0 := by
  by_cases eq : left.1 = right.1
  · rw [dite_eq_left eq, signedGramEntry, ite_eq_left eq]
    cases hf : RowFamily.findBlock s K left.1 with
    | none =>
      have th : (RowFamily.decodeRows s w.val).testCount K left.1 = 0 := by
        simp [RowFamily.decodeRows, hf]
      exact (Nat.not_lt_zero _ (th ▸ hl)).elim
    | some b =>
      have th : (RowFamily.decodeRows s w.val).testCount K left.1 = (RowFamily.block s b).tests := by
        simp [RowFamily.decodeRows, hf]
      have hi := th ▸ hl
      have hj : right.2 < (RowFamily.block s b).tests :=
        (show (RowFamily.decodeRows s w.val).testCount K right.1 = (RowFamily.block s b).tests by rw [← eq, th]) ▸ hr
      dsimp only
      rw [dite_eq_left hi, dite_eq_left hj, read_pipeMaps]
      have rep := findBlock_spec s K left.1 b hf
      have eqK := rep.1
      have mesh := RowFamily.mesh_valid s w
      have valid (cell : Fin n) :
          Breakdown.CellCert.CellAnalysis.IsCellBox (CellMesh.decodeBox (RowFamily.meshData s w.val) cell) :=
        mesh.box_valid cell
      erw [CellPolynomials.testBlockMatrix_entry _ _ K (valid K)]
      change _ = ∑ c : Fin 3, CellPolynomials.polynomialPairing
        (CellMesh.decodeBox (RowFamily.meshData s w.val) K)
        ((RowFamily.decodeRows s w.val).testField K left.1 right.2 c)
        ((RowFamily.decodeRows s w.val).testField K left.1 left.2 c)
      by_cases same : left.1 = (RowFamily.block s b).label
      · rw [ite_eq_left same, complexEntry_eval]
        have h := signedRowBlockGram_eval s w b ⟨left.2,hi⟩ ⟨right.2,hj⟩ false
        dsimp only at h
        erw [CellPolynomials.testBlockMatrix_entry _ _ _ (valid (RowFamily.block s b).cell)] at h
        rw [← eqK, same]
        exact h
      · have sign : left.1 = -(RowFamily.block s b).label := (rep.2.resolve_left fun h => same h.symm).symm
        rw [ite_eq_right same, complexEntry_eval]
        have h := signedRowBlockGram_eval s w b ⟨left.2,hi⟩ ⟨right.2,hj⟩ true
        dsimp only at h
        erw [CellPolynomials.testBlockMatrix_entry _ _ _ (valid (RowFamily.block s b).cell)] at h
        rw [← eqK, sign]
        exact h
  · rw [dite_eq_right eq, signedGramEntry, ite_eq_right eq]
    rfl

end
end AlpogeBuckmaster.Translation.AssemblyEntryChecksNative
