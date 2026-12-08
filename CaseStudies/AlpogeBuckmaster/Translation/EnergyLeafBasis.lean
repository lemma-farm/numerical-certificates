import Translation.EnergyLeafMoments
import NumericalCertificates.Auxiliary

namespace AlpogeBuckmaster.Translation.EnergyLeaf

open NumericalCertificates
open Breakdown.CellCert.CellAnalysis
noncomputable section

/-- Physical monomial coefficients of the radial and height bases. -/
structure BasisTables (count : ℕ) where
  radial : Tensor ⟨.real, [count, count]⟩
  height : Tensor ⟨.real, [count, count]⟩

def basisCoefficient (c : Tensor ⟨.real, [count, count]⟩) (j i : ℕ) : ℝ :=
  if h : j < count ∧ i < count then c (pairCoord ⟨j, h.1⟩ ⟨i, h.2⟩) else 0

def BasisTables.decode (t : BasisTables count) : CellBases where
  radialCoef := basisCoefficient t.radial
  heightCoef := basisCoefficient t.height

/-- Only coefficients up through each basis polynomial's declared degree are used. -/
structure BasisTables.Matches (t : BasisTables count) (B : CellBases) : Prop where
  radial : ∀ (j i : Fin count), i ≤ j → t.radial (pairCoord j i) = B.radialCoef j.val i.val
  height : ∀ (j i : Fin count), i ≤ j → t.height (pairCoord j i) = B.heightCoef j.val i.val

theorem BasisTables.radialPoly_eq {t : BasisTables count} {B : CellBases}
    (h : t.Matches B) {j : ℕ} (hj : j < count) :
    radialPoly t.decode j = radialPoly B j := by
  unfold radialPoly
  apply Finset.sum_congr rfl
  intro i hi
  have hij : i ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hb : i < count := hij.trans_lt hj
  rw [show t.decode.radialCoef j i = B.radialCoef j i from by
    simpa only [BasisTables.decode, basisCoefficient, dite_eq_left (show j < count ∧ i < count from ⟨hj, hb⟩)] using
      h.radial ⟨j, hj⟩ ⟨i, hb⟩ hij]

theorem BasisTables.heightPoly_eq {t : BasisTables count} {B : CellBases}
    (h : t.Matches B) {l : ℕ} (hl : l < count) :
    heightPoly t.decode l = heightPoly B l := by
  unfold heightPoly
  apply Finset.sum_congr rfl
  intro i hi
  have hil : i ≤ l := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hb : i < count := hil.trans_lt hl
  rw [show t.decode.heightCoef l i = B.heightCoef l i from by
    simpa only [BasisTables.decode, basisCoefficient, dite_eq_left (show l < count ∧ i < count from ⟨hl, hb⟩)] using
      h.height ⟨l, hl⟩ ⟨i, hb⟩ hil]

end
end AlpogeBuckmaster.Translation.EnergyLeaf
