import Certificate.RealRowGram
import Translation.RealRowGram
import Translation.RowValues
import Auxiliary.ComplexCoordinates

namespace AlpogeBuckmaster.Translation.RealRowGramProgram
open NumericalCertificates RealNode ComplexNode RowFamily
open Breakdown.CertCell Breakdown.CellCert.CellAnalysis CellPolynomials
open TensorMap (pipeMaps_eval pairMaps_eval)
open private withInputs inputRefs liftRefs withBound withVars from NumericalCertificates.DSL
open private lookup sumPositions from NumericalCertificates.Real
open private weight weight_eq from NumericalCertificates.Auxiliary
open Classical
noncomputable section

private def partValue (p q : Bool) (z : ℂ) : ℝ :=
  if p = q then z.re else if p then z.im else -z.im

private theorem realPair_eval (p q : Bool) (z : Expr V .complex) (v : ∀ {k}, V k → Scalar k) :
    (realPair p q z).eval v = partValue p q (z.eval v) := by
  cases p <;> cases q <;> rfl

private theorem partValue_eq (p q : Bool) (z : ℂ) :
    partValue p q z = (rowPartFactor q * starRingEnd ℂ (rowPartFactor p) * z).re := by
  cases p <;> cases q <;> simp [partValue, rowPartFactor, Complex.mul_re]

private theorem eval_int_add (env : ∀ {k}, V k → Scalar k) (x y : Expr V .int) :
    (x + y).eval env = x.eval env + y.eval env := rfl

private theorem eval_int_sub (env : ∀ {k}, V k → Scalar k) (x y : Expr V .int) :
    (x - y).eval env = x.eval env - y.eval env := rfl

private theorem eval_int_mul (env : ∀ {k}, V k → Scalar k) (x y : Expr V .int) :
    (x * y).eval env = x.eval env * y.eval env := rfl

private theorem pair_at_zero (x : Fin m) (y : Fin n) (h : 0 < [m,n].length) :
    pairCoord x y ⟨0,h⟩ = x := rfl

private theorem pair_at_one (x : Fin m) (y : Fin n) (h : 1 < [m,n].length) :
    pairCoord x y ⟨1,h⟩ = y := rfl

private theorem pair_num_zero (x : Fin m) (y : Fin n) : pairCoord x y 0 = x := rfl

private theorem pair_num_one (x : Fin m) (y : Fin n) : pairCoord x y 1 = y := rfl

private theorem embedPart_eval (s : Layout n) (k : BlockId s) (p q : Fin (block s k).parts)
    (G : Tensor (CMat (block s k).tests (block s k).tests)) (a b : Fin (rows s)) :
    ((embedPart s k p q).eval (.cons G .nil)).get .here (pairCoord a b) =
      ∑ i : Fin (block s k).tests, ∑ j : Fin (block s k).tests,
        if row s a = ⟨k, i, p⟩ ∧ row s b = ⟨k, j, q⟩ then
          RealRowGram.harmonicWeight (block s k).label * partValue (p.val == 0) (q.val == 0)
            (G (pairCoord i j))
        else 0 := by
  unfold embedPart
  simp only [withInputs, inputRefs, liftRefs, withBound, NumericalCertificates.TensorMap.eval,
    NumericalCertificates.selectTensors, NumericalCertificates.Tuple.get,
    NumericalCertificates.Step.eval, withVars,
    NumericalCertificates.Expr.eval, sumPositions, realPair_eval]
  rw [sumMatrix]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have rowGate (x : Fin (rows s)) (t : Fin (block s k).tests) (u : Fin (block s k).parts) :
      (x.val : ℤ) = (rowStart s k : ℤ) + (block s k).parts * (t.val : ℤ) + u.val ↔
        row s x = ⟨k, t, u⟩ := by
    rw [Equiv.apply_eq_iff_eq_symm_apply, Fin.ext_iff, row_symm_val]
    push_cast
    exact Int.natCast_inj
  by_cases hz : (block s k).label = 0 <;>
    by_cases ha : row s a = ⟨k,i,p⟩ <;> by_cases hb : row s b = ⟨k,j,q⟩ <;>
    simp [lookup, pair_at_zero, pair_at_one, pair_num_zero, pair_num_one, indexEq, Expr.fromInteger, eval_int_add, eval_int_sub, eval_int_mul,
      Expr.eval, Tuple.get, sub_eq_zero,
      rowGate, RealRowGram.harmonicWeight, hz, ha, hb]

private theorem addResult_eval (s : Layout n) (A B : Tensor (Result s)) (a b : Fin (rows s)) :
    ((addResult s).eval (.cons A (.cons B .nil))).get .here (pairCoord a b) =
      A (pairCoord a b) + B (pairCoord a b) := by
  change (∑ i : Coord [rows s, rows s], ∑ j : Coord [rows s, rows s],
    (A i + B j) * weight a (i 0) * weight b (i 1) * weight a (j 0) * weight b (j 1)) = _
  simp_rw [sumMatrix]
  change (∑ i₀ : Fin (rows s), ∑ i₁ : Fin (rows s), ∑ j₀ : Fin (rows s), ∑ j₁ : Fin (rows s),
    (A (pairCoord i₀ i₁) + B (pairCoord j₀ j₁)) * weight a i₀ * weight b i₁ *
      weight a j₀ * weight b j₁) = _
  simp [weight_eq, mul_ite, ite_mul, Finset.sum_ite_irrel]

private theorem tupleOne {T : TensorTy} (x : Tuple Tensor [T]) :
    x = .cons (x.get .here) .nil := by
  cases x with | cons v tail => cases tail; rfl

private theorem sumResults_eval (s : Layout n) (ms : List (TensorMap Γ [Result s]))
    (w : Tuple Tensor Γ) (a b : Fin (rows s)) :
    ((sumResults s ms).eval w).get .here (pairCoord a b) =
      (ms.map (fun m => (m.eval w).get .here (pairCoord a b))).sum := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
      simp only [sumResults, List.foldr_cons, List.map_cons, List.sum_cons]
      change (((m.pairMaps (sumResults s ms)).pipeMaps (addResult s)).eval w).get .here _ = _
      rw [pipeMaps_eval, pairMaps_eval]
      rw [← ih, tupleOne (m.eval w), tupleOne ((sumResults s ms).eval w)]
      exact addResult_eval s _ _ a b

private theorem endpoint_tensor (s : Layout n) (w : Tensor (Data s)) (j : Fin (4*n)) :
    (CellRows.endpoint (.here : Slot [Data s] _) j.val).eval (.cons w .nil) =
      (fun _ => CellMesh.readWall (meshData s w) j) := by
  rw [meshData_wall]
  funext o
  have h : o = (fun i => Fin.elim0 i) := funext fun i => Fin.elim0 i
  rw [h]
  rfl

private theorem gramInput_eval (s : Layout n) (w : Tensor (Data s)) (k : BlockId s) :
    let K := CellMesh.decodeBox (meshData s w) (block s k).cell
    (gramInput s k).eval (.cons w .nil) = .cons (blockCoefficients s w k)
      (.cons (fun _ => K.r₁) (.cons (fun _ => K.r₂) (.cons (fun _ => K.z₁)
        (.cons (fun _ => K.z₂) .nil)))) := by
  let K := CellMesh.decodeBox (meshData s w) (block s k).cell
  change Tuple.cons (F := Tensor) (blockCoefficients s w k)
    (.cons ((CellRows.endpoint (.here : Slot [Data s] _) (CellMesh.wall (block s k).cell 0)).eval (.cons w .nil))
    (.cons ((CellRows.endpoint (.here : Slot [Data s] _) (CellMesh.wall (block s k).cell 1)).eval (.cons w .nil))
    (.cons ((CellRows.endpoint (.here : Slot [Data s] _) (CellMesh.wall (block s k).cell 2)).eval (.cons w .nil))
    (.cons ((CellRows.endpoint (.here : Slot [Data s] _) (CellMesh.wall (block s k).cell 3)).eval (.cons w .nil)) .nil)))) = _
  simp only [endpoint_tensor, CellMesh.decodeBox]

private theorem complexBlock_eval (s : Layout n) (w : (RowFamily.certificate s).witness)
    (k : BlockId s) (i j : Fin (block s k).tests) :
    let R := decodeRows s w.val
    let box := CellMesh.decodeBox (meshData s w.val)
    ((complexBlock s k).eval (.cons w.val .nil)).get .here (pairCoord i j) =
      ∑ c : Fin 3, polynomialPairing (box (block s k).cell)
        (R.testField (block s k).cell (block s k).label j c)
        (R.testField (block s k).cell (block s k).label i c) := by
  dsimp only
  have hbox : IsCellBox (CellMesh.decodeBox (meshData s w.val) (block s k).cell) :=
    (mesh_valid s w).box_valid _
  rw [complexBlock, pipeMaps_eval, gramInput_eval, representative_gram,
    testBlockMatrix_entry _ _ _ hbox]
  rfl

private theorem polynomialPairing_scale (K : CellBox) (P Q : CellPoly) (u v : ℂ) :
    polynomialPairing K (P.scale u) (Q.scale v) =
      (u * starRingEnd ℂ v) * polynomialPairing K P Q := by
  unfold polynomialPairing
  simp only [Finset.mul_sum, CellPoly.scale, map_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem realBlock_eval (s : Layout n) (w : Tensor (Data s)) (k : BlockId s)
    (a b : Fin (rows s)) :
    ((realBlock s k).eval (.cons w .nil)).get .here (pairCoord a b) =
      ∑ p : Fin (block s k).parts, ∑ q : Fin (block s k).parts,
        ∑ i : Fin (block s k).tests, ∑ j : Fin (block s k).tests,
          if row s a = ⟨k,i,p⟩ ∧ row s b = ⟨k,j,q⟩ then
            RealRowGram.harmonicWeight (block s k).label * partValue (p.val == 0) (q.val == 0)
              (((complexBlock s k).eval (.cons w .nil)).get .here (pairCoord i j))
          else 0 := by
  rw [realBlock, pipeMaps_eval]
  generalize hx : (complexBlock s k).eval (.cons w .nil) = x
  rw [tupleOne x]
  simp only [sumResults_eval, List.map_ofFn, List.sum_ofFn, Function.comp_apply, embedPart_eval, Tuple.get]

private theorem realBlock_outside (s : Layout n) (w : Tensor (Data s)) (k : BlockId s)
    (a b : RowIndex s) (out : a.1 ≠ k ∨ b.1 ≠ k) :
    ((realBlock s k).eval (.cons w .nil)).get .here (pairCoord ((row s).symm a) ((row s).symm b)) = 0 := by
  rw [realBlock_eval]
  have dead (p q : Fin (block s k).parts) (i j : Fin (block s k).tests) :
      ¬ (a = ⟨k,i,p⟩ ∧ b = ⟨k,j,q⟩) := fun h =>
    out.elim (fun ha => ha (congrArg Sigma.fst h.1)) (fun hb => hb (congrArg Sigma.fst h.2))
  simp [dead]

private theorem realBlock_inside (s : Layout n) (w : Tensor (Data s)) (k : BlockId s)
    (p q : Fin (block s k).parts) (i j : Fin (block s k).tests) :
    ((realBlock s k).eval (.cons w .nil)).get .here
      (pairCoord ((row s).symm ⟨k,i,p⟩) ((row s).symm ⟨k,j,q⟩)) =
       RealRowGram.harmonicWeight (block s k).label * partValue (p.val == 0) (q.val == 0)
         (((complexBlock s k).eval (.cons w .nil)).get .here (pairCoord i j)) := by
  rw [realBlock_eval]
  have member (t u : Fin (block s k).tests) (r v : Fin (block s k).parts) :
      (⟨k,t,r⟩ : RowIndex s) = ⟨k,u,v⟩ ↔ t = u ∧ r = v := by simp
  simp only [Equiv.apply_symm_apply, member]
  rw [Fintype.sum_eq_single p]
  · rw [Fintype.sum_eq_single q]
    · simp [ite_and]
    · intro q' nq
      simp [Ne.symm nq]
  · intro p' np
    simp [Ne.symm np]

open private unique_rep from Translation.RowValues in
private theorem gram_eval_indices (s : Layout n) (w : (RowFamily.certificate s).witness)
    (a b : RowIndex s) :
    ((gram s).eval (.cons w.val .nil)).get .here (pairCoord ((row s).symm a) ((row s).symm b)) =
      RealRowGram.finiteGram (decodeRows s w.val) (CellMesh.decodeBox (meshData s w.val))
        ((row s).symm a) ((row s).symm b) := by
  let R := decodeRows s w.val
  let box := CellMesh.decodeBox (meshData s w.val)
  have cell (i : RowIndex s) : R.cellOf ((row s).symm i) = (block s i.1).cell := by
    change (block s ((row s) ((row s).symm i)).1).cell = _
    rw [Equiv.apply_symm_apply]
  have label (i : RowIndex s) : R.labelOf ((row s).symm i) = (block s i.1).label := by
    change (block s ((row s) ((row s).symm i)).1).label = _
    rw [Equiv.apply_symm_apply]
  have part (i : RowIndex s) : R.realPart ((row s).symm i) = (i.2.2.val == 0) := by
    change (((row s) ((row s).symm i)).2.2.val == 0) = _
    rw [Equiv.apply_symm_apply]
  have test (i : RowIndex s) : R.testOf ((row s).symm i) = i.2.1.val := by
    change ((row s) ((row s).symm i)).2.1.val = _
    rw [Equiv.apply_symm_apply]
  change _ = RealRowGram.finiteGram R box _ _
  rw [gram, sumResults_eval, List.map_ofFn, List.sum_ofFn]
  simp only [Function.comp_apply]
  rcases a with ⟨k,i,p⟩
  rcases b with ⟨l,j,q⟩
  by_cases h : k = l
  · subst l
    rw [Fintype.sum_eq_single k]
    · rw [realBlock_inside, complexBlock_eval, partValue_eq]
      unfold RealRowGram.finiteGram
      simp only [cell, label, and_self, ite_true, RealRowGram.scaledTest, part, test,
        polynomialPairing_scale, ← Finset.mul_sum]
      rfl
    · intro k' hk'
      exact realBlock_outside s w.val k' ⟨k,i,p⟩ ⟨k,j,q⟩ (Or.inl (Ne.symm hk'))
  · have diff : ¬ ((block s k).cell = (block s l).cell ∧ (block s k).label = (block s l).label) := by
      rintro ⟨hc,hl⟩
      exact h (unique_rep s (layout_valid s w) k l ⟨hc, Or.inl hl⟩)
    simp only [RealRowGram.finiteGram, cell, label, diff, ite_false]
    apply Finset.sum_eq_zero
    intro l' _
    by_cases hk : k = l'
    · subst l'
      exact realBlock_outside s w.val k ⟨k,i,p⟩ ⟨l,j,q⟩ (Or.inr (Ne.symm h))
    · exact realBlock_outside s w.val l' ⟨k,i,p⟩ ⟨l,j,q⟩ (Or.inl hk)

/-- The executable Gram map reads the original mesh walls and the same
representative test coefficients as the finite real generator Gram. -/
theorem gram_eval_finite (s : Layout n) (w : (RowFamily.certificate s).witness)
    (a b : Fin (rows s)) :
    ((gram s).eval (.cons w.val .nil)).get .here (pairCoord a b) =
      RealRowGram.finiteGram (decodeRows s w.val) (CellMesh.decodeBox (meshData s w.val)) a b := by
  simpa only [Equiv.symm_apply_apply] using gram_eval_indices s w (row s a) (row s b)

/-- Migrate an array using the earlier `Fintype.equivFin` index by applying
this permutation to each row axis. The new ordinal is the count of rows
in earlier blocks, plus the test ordinal times the number of parts, plus
the part ordinal (zero for real and one for imaginary). -/
def reindexOldRow (s : Layout n) : Fin (rows s) ≃ Fin (rows s) :=
  (Fintype.equivFin (RowIndex s)).symm.trans (row s).symm

theorem row_reindexOldRow (s : Layout n) (i : Fin (rows s)) :
    row s (reindexOldRow s i) = (Fintype.equivFin (RowIndex s)).symm i := by
  simp [reindexOldRow]

/-- The paper's decoded test blocks are shared by both index conventions. -/
def oldRows (s : Layout n) (w : Tensor (Data s)) : RowValues n (rows s) :=
  let R := decodeRows s w
  { R with
    cellOf := R.cellOf ∘ reindexOldRow s
    labelOf := R.labelOf ∘ reindexOldRow s
    testOf := R.testOf ∘ reindexOldRow s
    realPart := R.realPart ∘ reindexOldRow s }

theorem generator_reindexOldRow (s : Layout n) (w : Tensor (Data s)) (i : Fin (rows s)) :
    (oldRows s w).generator i = (decodeRows s w).generator (reindexOldRow s i) := by
  rfl

end
end AlpogeBuckmaster.Translation.RealRowGramProgram
