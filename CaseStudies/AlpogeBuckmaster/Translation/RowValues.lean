import Translation.CellMesh
import Translation.RowGram
import Auxiliary.RowReality

namespace AlpogeBuckmaster.Translation.RowFamily
open NumericalCertificates Breakdown.CertCell ComplexNode

noncomputable section
open scoped ComplexOrder

abbrev BlockId (s : Layout n) := Fin s.blocks.length

def block (s : Layout n) (i : BlockId s) := s.blocks.get i

/-- A real row for every test, and its imaginary row exactly when the label
is nonzero. The row index carries its block, so counts can vary by label. -/
abbrev RowIndex (s : Layout n) :=
  (i : BlockId s) × (Fin (block s i).tests × Fin (if (block s i).label = 0 then 1 else 2))

private def row (s : Layout n) := (Fintype.equivFin (RowIndex s)).symm

def findBlock (s : Layout n) (cell : Fin n) (k : CellMesh.Key) : Option (BlockId s) :=
  (List.finRange s.blocks.length).find? (fun i => decide ((block s i).represents cell k))

def blockOffset (s : Layout n) (i : BlockId s) : ℕ :=
  (4*n+1) + ((s.blocks.take i.val).map Block.width).sum

def rowWeight (s : Layout n) (w : Tensor (Data s)) (i : BlockId s) : ℝ :=
  readScalar s w (blockOffset s i)

private def oriented (label k : CellMesh.Key) (v : ℂ) : ℂ :=
  if label = 0 then (v.re : ℂ) else if k = label then v else starRingEnd ℂ v

def blockCoefficients (s : Layout n) (w : Tensor (Data s)) (i : BlockId s) :=
  let b := block s i
  (CellRows.coefficientsAt b.tests b.degree (blockOffset s i+1) (.here : Slot [Data s] _)).eval (.cons w .nil)

private def componentPoly (s : Layout n) (w : Tensor (Data s)) (i : BlockId s) (k : CellMesh.Key)
    (t : Fin (block s i).tests) (c : Fin 3) : CellPoly :=
  let b := block s i
  ⟨b.degree, fun p q => oriented b.label k (blockCoefficients s w i (CellPolynomials.coeffCoord t c p q))⟩

def testPoly (s : Layout n) (w : Tensor (Data s)) (i : BlockId s) (k : CellMesh.Key)
    (t : ℕ) (c : Fin 3) : CellPoly :=
  if ht : t < (block s i).tests then componentPoly s w i k ⟨t,ht⟩ c else CellPoly.zero

/-- All fields in the authors' raw RowValues, constructed from one finite
witness. Off the listed label orbits the arrays are zero-extended. -/
def decodeRows (s : Layout n) (w : Tensor (Data s)) : RowValues n (Fintype.card (RowIndex s)) where
  cellOf a := (block s ((row s) a).1).cell
  labelOf a := (block s ((row s) a).1).label
  realPart a := ((row s) a).2.2.val == 0
  testOf a := ((row s) a).2.1.val
  testWeight cell k := ((findBlock s cell k).map (rowWeight s w)).getD 0
  testCount cell k := ((findBlock s cell k).map (fun i => (block s i).tests)).getD 0
  testField cell k t c := ((findBlock s cell k).map (fun i => testPoly s w i k t c)).getD CellPoly.zero

private theorem represents_neg (b : Block n) (i : Fin n) (k : CellMesh.Key) :
    b.represents i (-k) ↔ b.represents i k := by
  simp only [Block.represents, neg_eq_iff_eq_neg, neg_neg]
  tauto

theorem findBlock_neg (s : Layout n) (cell : Fin n) (k : CellMesh.Key) :
    findBlock s cell (-k) = findBlock s cell k := by simp [findBlock, represents_neg]

private theorem label_mem (s : Layout n) (i : BlockId s) : block s i ∈ s.blocks :=
  List.get_mem ..

private theorem findBlock_spec (s : Layout n) (cell : Fin n) (k : CellMesh.Key)
    (i : BlockId s) (hi : findBlock s cell k = some i) : (block s i).represents cell k :=
  of_decide_eq_true (List.find?_some (p := fun j => decide ((block s j).represents cell k)) hi)

private theorem unique_rep (s : Layout n) (hs : s.valid) (i j : BlockId s)
    (h : (block s i).represents (block s j).cell (block s j).label) : i = j := by
  rcases lt_trichotomy i j with lt|eq|gt
  · exact False.elim ((hs.2.2.2.rel_get_of_lt lt) h)
  · exact eq
  · have rev : (block s j).represents (block s i).cell (block s i).label := by
      refine ⟨h.1.symm,?_⟩
      rcases h.2 with e|e
      · exact Or.inl e.symm
      · exact Or.inr (by rw [← e, neg_neg])
    exact False.elim ((hs.2.2.2.rel_get_of_lt gt) rev)

private theorem findBlock_self (s : Layout n) (hs : s.valid) (i : BlockId s) :
    findBlock s (block s i).cell (block s i).label = some i := by
  let k := (block s i).label
  let cell := (block s i).cell
  have existsBlock : (findBlock s cell k).isSome := by
    apply List.find?_isSome.mpr
    exact ⟨i,List.mem_finRange i,decide_eq_true ⟨rfl,Or.inl rfl⟩⟩
  obtain ⟨j,hj⟩ := Option.isSome_iff_exists.mp existsBlock
  exact hj.trans (congrArg some (unique_rep s hs j i (findBlock_spec s cell k j hj)))

private theorem split_at_block (s : Layout n) (j : BlockId s) :
    s.blocks = s.blocks.take j.val ++ block s j :: s.blocks.drop (j.val+1) := by
  change s.blocks = s.blocks.take j.val ++ s.blocks[j.val] :: _
  rw [List.getElem_cons_drop, List.take_append_drop]

/-- At the representative label the decoded field is exactly the polynomial
read by the DSL, including at label zero. -/
theorem representative_field (s : Layout n) (w : (certificate s).witness) (i : BlockId s)
    (t : Fin (block s i).tests) (c : Fin 3) :
    (decodeRows s w.val).testField (block s i).cell (block s i).label t c =
      CellPolynomials.tablePoly (blockCoefficients s w.val i) t c := by
  simp only [decodeRows,findBlock_self s (layout_valid s w),Option.map_some,Option.getD_some,
    testPoly,dite_eq_left t.isLt]
  unfold componentPoly CellPolynomials.tablePoly
  apply congrArg (CellPoly.mk (block s i).degree)
  funext p q
  by_cases hz : (block s i).label = 0
  · simp only [oriented,hz,↓reduceIte]
    exact coefficients_real_at_zero s w _ _ _ (split_at_block s i) hz (CellPolynomials.coeffCoord t c p q)
  · simp [oriented,hz]

theorem representative_count (s : Layout n) (w : (certificate s).witness) (b : BlockId s) :
    (decodeRows s w.val).testCount (block s b).cell (block s b).label = (block s b).tests := by
  simp [decodeRows, findBlock_self s (layout_valid s w)]

/-- The actual Gram tensor on the shared candidate and the authors' matrix
agree entry for entry on the block's representative label. -/
theorem representative_gram (s : Layout n) (w : (certificate s).witness) (b : BlockId s)
    (i j : Fin (block s b).tests) :
    let B := block s b
    let box := CellMesh.decodeBox (meshData s w.val)
    let K := box B.cell
    let a := blockCoefficients s w.val b
    ((CellPolynomials.testBlockMatrix B.tests B.degree B.degree).eval
      (.cons a (.cons (fun _ => K.r₁) (.cons (fun _ => K.r₂)
      (.cons (fun _ => K.z₁) (.cons (fun _ => K.z₂) .nil)))))).get .here (pairCoord i j) =
      (decodeRows s w.val).testBlockMatrix box B.cell B.label
        (i.cast (representative_count s w b).symm) (j.cast (representative_count s w b).symm) := by
  intro B box K a
  rw [CellPolynomials.gram_eval_integral a K ((mesh_valid s w).box_valid B.cell)]
  unfold RowValues.testBlockMatrix
  simp only [Fin.val_cast, B, representative_field s w b j, representative_field s w b i]
  rfl

private theorem neg_fixed (k : CellMesh.Key) (h : -k = k) : k = 0 := by
  obtain ⟨a,b⟩ := k
  have ha : -a = a := congrArg Prod.fst h
  have hb : -b = b := congrArg Prod.snd h
  exact Prod.ext (by change a = 0; omega) (by change b = 0; omega)

private theorem oriented_neg (label k : CellMesh.Key) (h : label = k ∨ -label = k) (v : ℂ) :
    oriented label (-k) v = starRingEnd ℂ (oriented label k v) := by
  by_cases hz : label = 0
  · simp [oriented,hz]
  · have hn : -label ≠ label := fun e => hz (neg_fixed label e)
    rcases h with rfl|rfl <;> simp [oriented,hz,hn]

private theorem testPoly_neg (s : Layout n) (w : Tensor (Data s)) (i : BlockId s) (k : CellMesh.Key)
    (h : (block s i).label = k ∨ -(block s i).label = k) (t : ℕ) (c : Fin 3)
    (K : Breakdown.CellCert.CellAnalysis.CellBox) (p : ℝ × ℝ) :
    (testPoly s w i (-k) t c).eval K p = starRingEnd ℂ ((testPoly s w i k t c).eval K p) := by
  by_cases ht : t < (block s i).tests
  · simp only [testPoly, dite_eq_left ht]
    simp only [componentPoly, CellPoly.eval, map_sum, map_mul, map_pow, Complex.conj_ofReal,
      oriented_neg _ _ h]
    rfl
  · simp only [testPoly, dite_eq_right ht]
    simp [CellPoly.zero,CellPoly.eval]

/-- Conjugacy is obtained by constructing the two signed fields from one
table. At the zero label the decoder uses the real coefficients projected by
the zero-label reality check. -/
theorem tests_conj (s : Layout n) (w : Tensor (Data s)) (cell : Fin n) (k : CellMesh.Key)
    (t : ℕ) (c : Fin 3) (p : ℝ × ℝ) :
    let R := decodeRows s w
    let K := CellMesh.decodeBox (meshData s w) cell
    (R.testField cell (-k) t c).eval K p = starRingEnd ℂ ((R.testField cell k t c).eval K p) := by
  intro R K
  simp only [R,decodeRows,findBlock_neg]
  cases e : findBlock s cell k with
  | none => simp [CellPoly.zero,CellPoly.eval]
  | some i => exact testPoly_neg s w i k (findBlock_spec s cell k i e).2 t c K p

/-- The signed lookup uses the same weight and test count on both sides. -/
theorem signed_weight_count (s : Layout n) (w : Tensor (Data s)) (cell : Fin n) (k : CellMesh.Key) :
    (decodeRows s w).testWeight cell (-k) = (decodeRows s w).testWeight cell k ∧
    (decodeRows s w).testCount cell (-k) = (decodeRows s w).testCount cell k := by
  simp [decodeRows,findBlock_neg]

/-- Testing a label of the mesh gives a strictly positive weight bounded by
the cap stored directly after the mesh. Both signs refer to the same slot. -/
theorem tested_weights (s : Layout n) (w : (certificate s).witness)
    (cell : Fin n) (k : CellMesh.Key) (hk : k ∈ (s.mesh.cells cell).tested) :
    let weight := (decodeRows s w.val).testWeight cell k
    0 < weight ∧ weight ≤ weightCap s w.val := by
  obtain ⟨b,hb,rep⟩ := (layout_valid s w).2.2.1 cell k hk
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp hb
  have present : (findBlock s cell k).isSome := by
    apply List.find?_isSome.mpr
    exact ⟨i,List.mem_finRange i,decide_eq_true (show (s.blocks.get i).represents cell k by rw [hi]; exact rep)⟩
  obtain ⟨j,hj⟩ := Option.isSome_iff_exists.mp present
  have splitList := split_at_block s j
  simpa [decodeRows,hj,rowWeight,blockOffset] using block_weight_bounds s w _ _ _ splitList

theorem row_representation (s : Layout n) (w : Tensor (Data s)) (a : Fin (Fintype.card (RowIndex s))) :
    let R := decodeRows s w
    ∃ (b : BlockId s) (t : Fin (block s b).tests), R.cellOf a = (block s b).cell ∧
      R.labelOf a = (block s b).label ∧ R.testOf a = t.val :=
  ⟨((row s) a).1, ((row s) a).2.1, rfl, rfl, rfl⟩

/-- The chosen finite indexing covers the elementary validity clauses for
every row, including self-opposite labels and zero-test blocks. -/
theorem row_index_clauses (s : Layout n) (w : (certificate s).witness) :
    let R := decodeRows s w.val
    (∀ a, R.labelOf a ∈ (s.mesh.cells (R.cellOf a)).tested) ∧
    (∀ a, R.testOf a < R.testCount (R.cellOf a) (R.labelOf a)) ∧
    (∀ a, R.labelOf a = -R.labelOf a → R.realPart a = true) := by
  let hs := layout_valid s w
  refine ⟨fun a => hs.2.1 _ (label_mem s ((row s) a).1), ?_, ?_⟩
  · intro a
    simp [decodeRows,findBlock_self s hs]
  · intro a h
    let t := (row s) a
    have hz := neg_fixed (block s t.1).label h.symm
    have bound : t.2.2.val < 1 := lt_of_lt_of_le t.2.2.isLt (by simp [hz])
    change (t.2.2.val == 0) = true
    exact beq_iff_eq.mpr (by omega)

private theorem rowIndex_ext (s : Layout n) (hs : s.valid) (u v : RowIndex s)
    (hc : (block s u.1).cell = (block s v.1).cell) (hk : (block s u.1).label = (block s v.1).label)
    (ht : u.2.1.val = v.2.1.val) (hp : (u.2.2.val == 0) = (v.2.2.val == 0)) : u = v := by
  rcases u with ⟨i,ti,pi⟩
  rcases v with ⟨j,tj,pj⟩
  have e := unique_rep s hs i j ⟨hc,Or.inl hk⟩
  subst j
  have et : ti = tj := Fin.ext ht
  have ep : pi = pj := by
    apply Fin.ext
    change (pi.val == 0) = (pj.val == 0) at hp
    have bound : (if (block s i).label = 0 then 1 else 2 : ℕ) ≤ 2 := by split <;> decide
    have hb₁ := lt_of_lt_of_le pi.isLt bound
    have hb₂ := lt_of_lt_of_le pj.isLt bound
    by_cases a : pi.val = 0 <;> by_cases b : pj.val = 0 <;> simp_all; omega
  cases et
  cases ep
  rfl

theorem rows_distinct (s : Layout n) (w : (certificate s).witness) :
    let R := decodeRows s w.val
    ∀ a b, R.cellOf a = R.cellOf b → R.labelOf a = R.labelOf b → R.testOf a = R.testOf b →
      R.realPart a = R.realPart b → a = b := by
  intro R a b hc hk ht hp
  exact (row s).injective (rowIndex_ext s (layout_valid s w) _ _ hc hk ht hp)

theorem rows_one_member (s : Layout n) (w : (certificate s).witness) :
    let R := decodeRows s w.val
    ∀ a b, R.cellOf a = R.cellOf b → R.labelOf a = -R.labelOf b → R.labelOf a = R.labelOf b := by
  intro R a b hc hk
  have he := unique_rep s (layout_valid s w) ((row s) a).1 ((row s) b).1
    ⟨hc,Or.inr (by change -(R.labelOf a) = R.labelOf b; rw [hk,neg_neg])⟩
  exact congrArg (fun i => (block s i).label) he

/-- Both real and imaginary rows are present at each nonzero sign orbit; the
zero label has exactly the real row. -/
theorem rows_complete (s : Layout n) (w : Tensor (Data s)) :
    let R := decodeRows s w
    ∀ cell k t, t < R.testCount cell k → ∀ part : Bool, (k = -k → part = true) →
      ∃ a, R.cellOf a = cell ∧ (R.labelOf a = k ∨ R.labelOf a = -k) ∧
        R.testOf a = t ∧ R.realPart a = part := by
  intro R cell k t ht part onlyReal
  cases e : findBlock s cell k with
  | none => simp [R,decodeRows,e] at ht
  | some i =>
    have h := findBlock_spec s cell k i e
    have bound : t < (block s i).tests := by simpa [R,decodeRows,e] using ht
    have zeroReal (hz : (block s i).label = 0) : part = true := by
      have hk : k = 0 := by rcases h.2 with h|h <;> simpa [hz] using h.symm
      exact onlyReal (by simp [hk])
    let p : Fin (if (block s i).label = 0 then 1 else 2) :=
      ⟨if part then 0 else 1, by
        by_cases hz : (block s i).label = 0
        · simp [hz,zeroReal hz]
        · cases part <;> simp [hz]⟩
    let idx : RowIndex s := ⟨i,⟨t,bound⟩,p⟩
    obtain ⟨a,ha⟩ := (row s).surjective idx
    refine ⟨a,?_⟩
    change (block s ((row s) a).1).cell = cell ∧
      ((block s ((row s) a).1).label = k ∨ (block s ((row s) a).1).label = -k) ∧
      ((row s) a).2.1.val = t ∧ (((row s) a).2.2.val == 0) = part
    rw [ha]
    refine ⟨h.1,?_,rfl,?_⟩
    · rcases h.2 with h|h
      · exact Or.inl h
      · exact Or.inr (by rw [← h,neg_neg])
    · cases part <;> rfl

/-- Assemble the raw IsRowValues predicate. The three remaining bridges are
the derivative, axis-trace and Gram checks on the decoded polynomials. All
other fields follow from the row-family witness and its finite indexing. -/
theorem isRowValues_of_field_checks (s : Layout n) (w : (certificate s).witness)
    (divergence : ∀ a (p : ℝ × ℝ),
      let R := decodeRows s w.val
      let box := CellMesh.decodeBox (meshData s w.val)
      (p.1 : ℂ) * deriv (fun r => R.testValue box a 0 (r,p.2)) p.1 + R.testValue box a 0 p +
        Complex.I * (labelAzimuth s.azimuthOrder (R.labelOf a) : ℂ) * R.testValue box a 1 p +
        (p.1 : ℂ) * deriv (fun z => R.testValue box a 2 (p.1,z)) p.2 = 0)
    (axis : ∀ a (p : ℝ × ℝ),
      let R := decodeRows s w.val
      let box := CellMesh.decodeBox (meshData s w.val)
      (box (R.cellOf a)).IsAxis → p.1 = 0 → R.testValue box a 0 p = 0 ∧ R.testValue box a 1 p = 0)
    (gram : ∀ cell, ∀ k ∈ (s.mesh.cells cell).tested,
      ((decodeRows s w.val).testBlockMatrix (CellMesh.decodeBox (meshData s w.val)) cell k).PosDef) :
    Instance.IsRowValues (CellMesh.decodeMesh s.mesh (meshData s w.val)) (decodeRows s w.val)
      s.azimuthOrder (weightCap s w.val) where
  mesh_valid := mesh_valid s w
  azimuth_pos := (layout_valid s w).1
  row_tested := (row_index_clauses s w).1
  test_index := (row_index_clauses s w).2.1
  rows_distinct := rows_distinct s w
  weight_pos := fun cell k hk => (tested_weights s w cell k hk).1
  weight_le := fun cell k hk => (tested_weights s w cell k hk).2
  weight_neg := fun cell k _ => (signed_weight_count s w.val cell k).1
  tests_conj := fun cell k _ => ⟨(signed_weight_count s w.val cell k).2,
    fun t _ c p => tests_conj s w.val cell k t c p⟩
  rows_one_member := rows_one_member s w
  zero_label_real := (row_index_clauses s w).2.2
  rows_complete := fun cell k _ t ht part h => rows_complete s w.val cell k t ht part h
  test_solenoidal := divergence
  test_axis := axis
  block_posDef := gram

end
end AlpogeBuckmaster.Translation.RowFamily
