import Certificate.AssemblyRowFunctionalNativeBandViews
import Translation.AssemblyRowFunctionalNativeBand
import Translation.InstanceDataModel

namespace AlpogeBuckmaster.Translation.AssemblyRows.NativeBand

open NumericalCertificates ComplexNode
open TreeCandidate.Program (Values read read_pipeMaps)
open AssemblyElimination (ofCoeff Coeff)
open Breakdown.CertCell
open private collect from Translation.AssemblyRowCrossCoefficients
open private oriented componentPoly from Translation.RowValues

noncomputable section

private def orientValue (realMode sameLabel : Bool) (z : ℂ) : ℂ :=
  if realMode then (z.re : ℂ) else if sameLabel then z else starRingEnd ℂ z

private theorem orientValue_eq (label orbit : ℤ × ℤ) (z : ℂ) :
    orientValue (decide (orbit = 0)) (decide (label = orbit)) z = oriented orbit label z := by
  simp [orientValue, oriented]

private theorem orientValue_sum [Fintype ι] (r s : Bool) (g : ι → ℝ) (f : ι → ℂ) :
    orientValue r s (∑ u, (g u : ℂ) * f u) = ∑ u, (g u : ℂ) * orientValue r s (f u) := by
  cases r <;> cases s
  · simp [orientValue, map_sum, map_mul]
  · rfl
  · simp [orientValue, Complex.re_sum, Complex.mul_re, Complex.ofReal_sum, Complex.ofReal_mul]
  · simp [orientValue, Complex.re_sum, Complex.mul_re, Complex.ofReal_sum, Complex.ofReal_mul]

private def address (start d : ℕ) (i j : Fin (d+1)) : ℕ := start + i.val*(d+1)+j.val

private def lookupGate (a b : ℤ) : ℂ := (((if a - b = 0 then 1 else 0 : ℤ) : ℝ) : ℂ)

private theorem lookupEval (w : Tensor (CVec m)) (p : Fin m) (f : ℂ → ℂ) :
    (∑ u : Coord [m], lookupGate (u 0).val p.val * f (w u)) = f (w (vecCoord p)) := by
  rw [sumVector]
  change (∑ i : Fin m, lookupGate i.val p.val * f (w (vecCoord i))) = _
  simp only [lookupGate, sub_eq_zero, Int.natCast_inj, Fin.val_inj, apply_ite,
    Int.cast_one, Int.cast_zero, Complex.ofReal_one, Complex.ofReal_zero, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private theorem orientedMatrix_entry (w : Tensor (CVec m)) (offset : ℕ) (r s : Bool)
    (i j : Fin (d+1)) (valid : address offset d i j < m) :
    read (orientedMatrix offset r s) w (pairCoord i j) =
      orientValue r s (w (vecCoord ⟨address offset d i j, valid⟩)) := by
  let k : Fin m := ⟨address offset d i j, valid⟩
  have hv : (k.val : ℤ) = offset + (i.val : ℤ)*(d+1 : ℕ) + j.val := by
    simp [k, address]
  have eq : read (orientedMatrix offset r s) w (pairCoord i j) =
      ∑ u : Coord [m], lookupGate (u 0).val (offset + (i.val : ℤ)*(d+1 : ℕ) + j.val) *
        orientValue r s (w u) := by
    cases r <;> cases s <;> rfl
  rw [eq, ← hv, lookupEval]

/-- Zero coefficient slices retain the fixed shape of the compiled candidate. -/
def zeroCoefficients (P : TensorTy) (d : ℕ) : Coefficients P d :=
  tensorMap [_w] =>
    letTensor zero : CoefficientTable d := ∑ᵀ (i,j) over [] => 0;
    yieldTensors [zero]

private theorem crossPad_zero (h : CellPoly.zero.deg ≤ d) : crossPad CellPoly.zero h = 0 := by
  funext i j
  simp [crossPad, collect, CellPoly.zero]

private def orientedSlice (view : Values P (CVec m)) (start d out : ℕ)
    (label orbit : ℤ × ℤ) : Coefficients P out :=
  (view.pipeMaps (orientedMatrix (d := d) start (decide (orbit = 0)) (decide (label = orbit)))).pipeMaps
    (extendCoefficients d out)

private theorem orientedSlice_read (view : Values P (CVec m)) (w : Tensor P)
    (start d out : ℕ) (label orbit : ℤ × ℤ) (hd : d ≤ out)
    (source : Fin (d+1) → Fin (d+1) → ℂ)
    (hsource : ∀ i j, read (orientedMatrix start (decide (orbit = 0)) (decide (label = orbit)))
      (read view w) (pairCoord i j) = source i j) :
    tableCoeff (read (orientedSlice view start d out label orbit) w) = crossPad (ofCoeff source) hd := by
  have h : tableCoeff (read (orientedMatrix start (decide (orbit = 0)) (decide (label = orbit)))
      (read view w)) = source := funext fun i => funext fun j => hsource i j
  funext i j
  unfold orientedSlice
  rw [show tableCoeff (read ((view.pipeMaps (orientedMatrix start (decide (orbit = 0))
       (decide (label = orbit)))).pipeMaps (extendCoefficients d out)) w) i j =
     crossPad (ofCoeff (tableCoeff (read (orientedMatrix start (decide (orbit = 0)) (decide (label = orbit)))
       (read view w)))) hd i j from by
    unfold tableCoeff
    simp only [read_pipeMaps]
    exact extend_eval hd _ _ _]
  rw [h]

private theorem padTransport {p q : CellPoly} (eq : p = q) (hp : p.deg ≤ d) (hq : q.deg ≤ d) :
    crossPad p hp = crossPad q hq := by
  subst q
  rfl

/-- Read a component of the model block selected by the same static cell and harmonic lookup. -/
def modelCoefficientTerm (s : InstanceModel.Layout n) (view : Values P (InstanceModel.Data s))
    (K : Fin n) (f : InstanceModel.Field) (label : ℤ × ℤ) (component out : ℕ) : Coefficients P out :=
  match InstanceModel.findBlock s K f label with
  | none => zeroCoefficients P out
  | some b =>
    let block := InstanceModel.block s b
    if component < block.field.components then
      orientedSlice view (InstanceModel.blockOffset s b + component*(block.degree+1)*(block.degree+1))
        block.degree out label block.label
    else zeroCoefficients P out

theorem modelCoefficientTerm_read (s : InstanceModel.Layout n) (view : Values P (InstanceModel.Data s))
    (w : Tensor P) (K : Fin n) (f : InstanceModel.Field) (label : ℤ × ℤ) (component out : ℕ)
    (hd : (InstanceModel.polynomial s (read view w) K f label component).deg ≤ out) :
    tableCoeff (read (modelCoefficientTerm s view K f label component out) w) =
      crossPad (InstanceModel.polynomial s (read view w) K f label component) hd := by
  revert hd
  unfold modelCoefficientTerm InstanceModel.polynomial
  generalize InstanceModel.findBlock s K f label = found
  cases found with
  | none =>
    intro hd
    simp only [Option.map_none, Option.getD_none, crossPad_zero]
    rfl
  | some b =>
    simp only [Option.map_some, Option.getD_some]
    let block := InstanceModel.block s b
    by_cases h : component < (InstanceModel.block s b).field.components
    · simp only [ite_eq_left h]
      intro hd
      let src (i j : Fin (block.degree+1)) :=
        oriented block.label label (read view w (vecCoord (InstanceModel.coefficientAddress s b ⟨component, h⟩ i j)))
      have poly : InstanceModel.blockPolynomial s (read view w) b label component = ofCoeff src :=
        dite_eq_left h
      have hd' : block.degree ≤ out := by
        change (ofCoeff src).deg ≤ out
        rwa [← poly]
      have actual : tableCoeff (read (orientedSlice view
          (InstanceModel.blockOffset s b + component*(block.degree+1)*(block.degree+1))
          block.degree out label block.label) w) = crossPad (ofCoeff src) hd' := by
        apply orientedSlice_read
        intro i j
        have pos : address (InstanceModel.blockOffset s b + component*(block.degree+1)*(block.degree+1))
            block.degree i j =
            (InstanceModel.coefficientAddress s b ⟨component, h⟩ i j).val := by
          unfold address InstanceModel.coefficientAddress
          ring
        have fit := pos.symm ▸ (InstanceModel.coefficientAddress s b ⟨component, h⟩ i j).isLt
        have entry := orientedMatrix_entry (read view w) _
          (decide (block.label = 0)) (decide (label = block.label)) i j fit
        refine entry.trans ?_
        have addr : (⟨_, fit⟩ : Fin (InstanceModel.Data s).shape.head!) =
            InstanceModel.coefficientAddress s b ⟨component, h⟩ i j := Fin.ext pos
        exact (congrArg (fun k => orientValue (decide (block.label = 0))
          (decide (label = block.label)) (read view w (vecCoord k))) addr).trans (orientValue_eq _ _ _)
      exact actual.trans (padTransport poly.symm hd' hd)
    · simp only [ite_eq_right h]
      intro hd
      have poly : InstanceModel.blockPolynomial s (read view w) b label component = CellPoly.zero :=
        dite_eq_right h
      exact (padTransport poly hd (poly ▸ hd)).trans (crossPad_zero _) |>.symm

set_option maxHeartbeats 500000 in
private theorem orientedRow_entry (s : RowFamily.Layout n) (w : Tensor (RowFamily.Data s))
    (b : RowFamily.BlockId s) (t : Fin (RowFamily.block s b).tests) (a : Fin 3)
    (i j : Fin ((RowFamily.block s b).degree+1)) (r h : Bool) :
    let d := (RowFamily.block s b).degree
    let start := RowFamily.blockOffset s b+1+(t.val*3+a.val)*(d+1)*(d+1)
    read (orientedMatrix start r h) w (pairCoord i j) =
      orientValue r h (RowFamily.blockCoefficients s w b (CellPolynomials.coeffCoord t a i j)) := by
  intro d start
  let x : ℤ := (start : ℤ)+(i.val : ℤ)*(d+1 : ℕ)+j.val
  let y : ℤ := ((RowFamily.blockOffset s b+1 : ℕ) : ℤ) +
    (((t.val : ℤ)*3+a.val)*(d+1 : ℕ)+i.val)*(d+1 : ℕ)+j.val
  have addr : x = y := by
    dsimp only [x, y, start]
    push_cast
    ring
  have lhs : read (orientedMatrix start r h) w (pairCoord i j) =
      ∑ u : Coord [(RowFamily.Data s).shape.head!], lookupGate (u 0).val x * orientValue r h (w u) := by
    cases r <;> cases h <;> rfl
  have rhs : RowFamily.blockCoefficients s w b (CellPolynomials.coeffCoord t a i j) =
      ∑ u : Coord [(RowFamily.Data s).shape.head!], lookupGate (u 0).val y * w u := by
    unfold RowFamily.blockCoefficients
    rfl
  rw [lhs, rhs, addr]
  exact (orientValue_sum r h (fun u : Coord [(RowFamily.Data s).shape.head!] =>
    ((if (u 0).val - y = 0 then 1 else 0 : ℤ) : ℝ)) w).symm

/-- Read the same tested polynomial and orientation as the row-family decoder. -/
def rowCoefficientTerm (s : RowFamily.Layout n) (view : Values P (RowFamily.Data s))
    (K : Fin n) (label : ℤ × ℤ) (test : ℕ) (a : Fin 3) (out : ℕ) : Coefficients P out :=
  match RowFamily.findBlock s K label with
  | none => zeroCoefficients P out
  | some b =>
    let block := RowFamily.block s b
    if test < block.tests then
      orientedSlice view (RowFamily.blockOffset s b+1+(test*3+a.val)*(block.degree+1)*(block.degree+1))
        block.degree out label block.label
    else zeroCoefficients P out

theorem rowCoefficientTerm_read (s : RowFamily.Layout n) (view : Values P (RowFamily.Data s))
    (w : Tensor P) (K : Fin n) (label : ℤ × ℤ) (test : ℕ) (a : Fin 3) (out : ℕ)
    (hd : ((RowFamily.decodeRows s (read view w)).testField K label test a).deg ≤ out) :
    tableCoeff (read (rowCoefficientTerm s view K label test a out) w) =
      crossPad ((RowFamily.decodeRows s (read view w)).testField K label test a) hd := by
  revert hd
  simp only [rowCoefficientTerm, RowFamily.decodeRows]
  generalize RowFamily.findBlock s K label = found
  cases found with
  | none =>
    intro hd
    simp only [Option.map_none, Option.getD_none, crossPad_zero]
    rfl
  | some b =>
    simp only [Option.map_some, Option.getD_some]
    let block := RowFamily.block s b
    by_cases h : test < (RowFamily.block s b).tests
    · simp only [ite_eq_left h]
      intro hd
      let src (i j : Fin (block.degree+1)) :=
        oriented block.label label
          (RowFamily.blockCoefficients s (read view w) b (CellPolynomials.coeffCoord ⟨test, h⟩ a i j))
      have poly : RowFamily.testPoly s (read view w) b label test a = ofCoeff src := by
        unfold RowFamily.testPoly
        rw [dite_eq_left h]
        rfl
      have hd' : block.degree ≤ out := by
        change (ofCoeff src).deg ≤ out
        rwa [← poly]
      have actual : tableCoeff (read (orientedSlice view
          (RowFamily.blockOffset s b+1+(test*3+a.val)*(block.degree+1)*(block.degree+1))
          block.degree out label block.label) w) = crossPad (ofCoeff src) hd' := by
        apply orientedSlice_read
        intro i j
        exact (orientedRow_entry s (read view w) b ⟨test, h⟩ a i j
          (decide (block.label = 0)) (decide (label = block.label))).trans (orientValue_eq _ _ _)
      exact actual.trans (padTransport poly.symm hd' hd)
    · simp only [ite_eq_right h]
      intro hd
      have poly : RowFamily.testPoly s (read view w) b label test a = CellPoly.zero := dite_eq_right h
      exact (padTransport poly hd (poly ▸ hd)).trans (crossPad_zero _) |>.symm

end
end AlpogeBuckmaster.Translation.AssemblyRows.NativeBand
