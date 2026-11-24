import Translation.AssemblyRowBand
import Translation.InstanceDataReductionNativeInputs

namespace AlpogeBuckmaster.Translation.InstanceData.Reduction.Native

open NumericalCertificates
open Breakdown.CertCell Breakdown.CertCell.Assembly
open AssemblyRows

noncomputable section
set_option hygiene false
set_option maxHeartbeats 1500000
set_option maxRecDepth 2400

private def modelDegree (s : InstanceModel.Layout n) (K : Fin n) : ℕ :=
  Finset.univ.sup fun b : InstanceModel.BlockId s =>
    if (InstanceModel.block s b).cell = K then (InstanceModel.block s b).degree else 0

private def testDegree (s : RowFamily.Layout n) (K : Fin n) : ℕ :=
  Finset.univ.sup fun b : RowFamily.BlockId s =>
    if (RowFamily.block s b).cell = K then (RowFamily.block s b).degree else 0

private theorem modelDegree_bound (s : InstanceModel.Layout n) (u : Tensor (InstanceModel.Data s))
    (K : Fin n) (f : InstanceModel.Field) (label : ℤ × ℤ) (c : ℕ) :
    (InstanceModel.polynomial s u K f label c).deg ≤ modelDegree s K := by
  cases found : InstanceModel.findBlock s K f label with
  | none => simp [InstanceModel.polynomial, found, CellPoly.zero]
  | some b =>
    have represents : (InstanceModel.block s b).represents K f label :=
      of_decide_eq_true (List.find?_some (p := fun j => decide ((InstanceModel.block s j).represents K f label)) found)
    have hk := represents.1
    have h : (InstanceModel.block s b).degree ≤ modelDegree s K := by
      unfold modelDegree
      simpa only [ite_eq_left hk] using (Finset.le_sup (f := fun j : InstanceModel.BlockId s =>
        if (InstanceModel.block s j).cell = K then (InstanceModel.block s j).degree else 0) (Finset.mem_univ b))
    unfold InstanceModel.polynomial
    simp only [found, Option.map_some, Option.getD_some, InstanceModel.blockPolynomial]
    split
    · exact h
    · exact Nat.zero_le _

private theorem testDegree_bound (s : RowFamily.Layout n) (u : Tensor (RowFamily.Data s))
    (K : Fin n) (label : ℤ × ℤ) (t : ℕ) (c : Fin 3) :
    ((RowFamily.decodeRows s u).testField K label t c).deg ≤ testDegree s K := by
  cases found : RowFamily.findBlock s K label with
  | none => simp [RowFamily.decodeRows, found, CellPoly.zero]
  | some b =>
    have represents : (RowFamily.block s b).represents K label :=
      of_decide_eq_true (List.find?_some (p := fun j => decide ((RowFamily.block s j).represents K label)) found)
    have hk := represents.1
    have h : (RowFamily.block s b).degree ≤ testDegree s K := by
      unfold testDegree
      simpa only [ite_eq_left hk] using (Finset.le_sup (f := fun j : RowFamily.BlockId s =>
        if (RowFamily.block s j).cell = K then (RowFamily.block s j).degree else 0) (Finset.mem_univ b))
    simp only [RowFamily.decodeRows, found, Option.map_some, Option.getD_some, RowFamily.testPoly]
    split
    · exact h
    · exact Nat.zero_le _

/-- Static common padding degree for the model and row polynomials in a cell. -/
def staticCrossDegree (s : Reduction.Layout n width c e m) (K : Fin n) : ℕ :=
  max (modelDegree s.model K) (testDegree (rowLayout s).rowShift.rows K)

/-- The polynomial data and row family determine the degree cap before any
assembly row selects its label and test. -/
theorem InputLayout.staticCrossBounds_onNativeLayer (s : Reduction.Layout n width c e m) (a : Sources s P)
    (v : InputLayout s a) (w : Tensor P) {R : CellCalculus.CellCalculusEntry (v.inputs s a w).D}
    (A : AssemblyEntry (v.inputs s a w).D R) : CrossDegreeBounds A (staticCrossDegree s) := by
  constructor
  · intro K i j
    let B := A.blocks K
    exact (testDegree_bound (rowLayout s).rowShift.rows
      (RowShift.rowData (rowLayout s).rowShift (rowData s (a.data w))) K
      (B.rowLabel i) (B.rowTest i) j).trans (le_max_right ..)
  · intro K i label _ j
    let B := A.blocks K
    exact (modelDegree_bound s.model (polynomialData s (a.data w)) K .velocity
      (B.rowLabel i - label) j.val).trans (le_max_left ..)
  · intro K i label _ j
    let B := A.blocks K
    exact (modelDegree_bound s.model (polynomialData s (a.data w)) K .vorticity
      (B.rowLabel i - label) j.val).trans (le_max_left ..)

theorem InputLayout.staticCrossBounds (s : Reduction.Layout n width c e m) (a : Sources s P)
    (v : InputLayout s a) (w : Tensor P) :
    CrossDegreeBounds (v.inputs s a w).Y.assembly (staticCrossDegree s) :=
  v.staticCrossBounds_onNativeLayer s a w (v.inputs s a w).Y.assembly

end
end AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
