import Certificate.TreeCandidatePack
import Translation.AssemblyCellBlocks

namespace AlpogeBuckmaster.Translation.AssemblyCellBlocks.Packed
open NumericalCertificates RealNode ComplexNode Breakdown.CertCell
open TreeCandidate.Packed (complexMatrix realMatrix realVector intMatrix fieldOffset)
noncomputable section

variable {D : CellLayerData k C nE nM} {R : CellCalculus.CellCalculusEntry D}

/-- Integer labels and test indices form the discrete part of a cell table. -/
structure Codes (a : CellAxes) where
  rowLabels : Fin a.rows → Fin 2 → ℤ
  rowTests : Fin a.rows → ℕ
  labelFlags : Fin (Fintype.card a.modes) → Fin 2 → ℤ

private def fields (a : CellAxes) : List ℕ :=
  let m := Fintype.card a.modes
  let p := m*a.vars*12*(a.degree+1)^2
  let r := m*a.rows*12*(a.degree+1)^2
  let tail := m*a.rows*12*(a.tailDegree+1)^2
  [a.vars^2,a.vars^2,a.rows*a.vars,a.rows^2,a.rows^2,a.rows^2,
    m*12,p,p,p,r,tail,m*8,m*13,8]

def polynomialBlock (offset : ℕ) : TensorMap [CVec total]
    [⟨.complex,[m,v,12,d+1,d+1]⟩] :=
  tensorMap [w] =>
    letTensor a : ⟨.complex,[m,v,12,d+1,d+1]⟩ := ∑ᵀ (i,j,k,x,y) over [w[h] as z] =>
      δ[h,.integer offset+(((i*.integer v+j)*12+k)*.integer (d+1)+x)*.integer (d+1)+y]*z;
    yieldTensors [a]

/-- Row-major position of one tensor coefficient in its contiguous polynomial block. -/
def polynomialAddress (offset v d : ℕ) (o : Coord [m,v,12,d+1,d+1]) : ℕ :=
  offset + ((((o 0).val*v+(o 1).val)*12+(o 2).val)*(d+1)+(o 3).val)*(d+1)+(o 4).val

theorem polynomialBlock_eval (offset : ℕ) (w : Tensor (CVec total)) (o : Coord [m,v,12,d+1,d+1])
    (valid : polynomialAddress offset v d o < total) :
    ((polynomialBlock offset).eval (.cons w .nil)).get .here o =
      w (vecCoord ⟨polynomialAddress offset v d o,valid⟩) := by
  let i : Fin total := ⟨polynomialAddress offset v d o,valid⟩
  have idx : (i.val : ℤ) = offset +
      ((((o 0).val*(v : ℤ)+(o 1).val)*12+(o 2).val)*(d+1 : ℕ)+(o 3).val)*(d+1 : ℕ)+(o 4).val := by
    simp [i,polynomialAddress]
  change (∑ u : Coord [total], (((if (u 0).val - ((offset : ℤ) +
    ((((o 0).val*(v : ℤ)+(o 1).val)*12+(o 2).val)*(d+1 : ℕ)+(o 3).val)*(d+1 : ℕ)+(o 4).val) = 0
      then 1 else 0 : ℤ) : ℝ) : ℂ) * w u) = w (vecCoord i)
  rw [← idx, sumVector]
  change (∑ j : Fin total, (((if (j.val : ℤ) - i.val = 0 then 1 else 0 : ℤ) : ℝ) : ℂ) * w (vecCoord j)) = _
  simp only [sub_eq_zero, Int.natCast_inj, Fin.val_inj, apply_ite, Int.cast_one, Int.cast_zero,
    Complex.ofReal_one, Complex.ofReal_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

private def read (p : TensorMap [P] [A]) (w : Tensor P) : Tensor A :=
  (p.eval (.cons w .nil)).get .here

private def cellTables (a : CellAxes) (c : Codes a) (start : ℕ) (w : Tensor (CVec total)) : a.Tables :=
  let atField := fieldOffset start (fields a)
  { potentialKept := read (complexMatrix (atField 0)) w
    pairingKept := read (complexMatrix (atField 1)) w
    rowMap := read (complexMatrix (atField 2)) w
    rowWeight := read (complexMatrix (atField 3)) w
    rowFull := read (complexMatrix (atField 4)) w
    rowInverse := read (complexMatrix (atField 5)) w
    rowLabels := read (intMatrix c.rowLabels) w
    rowTests := c.rowTests
    bandWeight := read (realMatrix (atField 6)) w
    potentialSource := read (polynomialBlock (atField 7)) w
    pairingSource := read (polynomialBlock (atField 8)) w
    bandMap := read (polynomialBlock (atField 9)) w
    rowBand := read (polynomialBlock (atField 10)) w
    rowTail := read (polynomialBlock (atField 11)) w
    labelFlags := read (intMatrix c.labelFlags) w
    tailBudget := read (realMatrix (atField 12)) w
    modeScalars := read (realMatrix (atField 13)) w
    cellScalars := read (realVector (atField 14)) w }

def width (L : Axes D R) : ℕ :=
  ((List.finRange D.mesh.count).map fun K => (fields (L.cell K)).sum).sum

/-- Read the fifteen numerical tables and discrete row data in mesh order
from the projected assembly block of the common candidate. -/
def tables (L : Axes D R) (c : ∀ K, Codes (L.cell K)) (view : TensorMap [P] [CVec (width L)])
    (w : Tensor P) : Tables L := fun K =>
  let start := (((List.finRange D.mesh.count).take K.val).map fun i => (fields (L.cell i)).sum).sum
  cellTables (L.cell K) (c K) start (read view w)

end
end AlpogeBuckmaster.Translation.AssemblyCellBlocks.Packed
