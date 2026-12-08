import Certificate.InstanceDataModel
import Translation.RowValues

namespace AlpogeBuckmaster.Translation.InstanceModel
open NumericalCertificates RealNode ComplexNode Breakdown.CertCell
open Breakdown.CellCert.CellAnalysis (CellBox)
open private oriented oriented_neg from Translation.RowValues
open private append_digit from Auxiliary.CellRows
noncomputable section

abbrev BlockId (s : Layout n) := Fin s.blocks.length
def block (s : Layout n) (i : BlockId s) := s.blocks.get i

def blockOffset (s : Layout n) (i : BlockId s) : ℕ :=
  1+9*n+((s.blocks.take i.val).map Block.width).sum

private theorem block_fits (s : Layout n) (i : BlockId s) :
    blockOffset s i + (block s i).width ≤ (Data s).shape.head! := by
  have split : s.blocks = s.blocks.take i.val ++ block s i :: s.blocks.drop (i.val+1) := by
    change s.blocks = s.blocks.take i.val ++ s.blocks[i.val] :: _
    rw [List.getElem_cons_drop, List.take_append_drop]
  have size := congrArg (fun bs : List (Block n) => (bs.map Block.width).sum) split
  simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons] at size
  change 1+9*n+_+_ ≤ 1+9*n+_
  omega

/-- Address of the coefficient of degree `(p,q)` in a stored component. -/
def coefficientAddress (s : Layout n) (i : BlockId s) (c : Fin (block s i).field.components)
    (p q : Fin ((block s i).degree+1)) : Fin (Data s).shape.head! :=
  ⟨blockOffset s i + (c.val*((block s i).degree+1)+p.val)*((block s i).degree+1)+q.val, by
    have lt := append_digit (append_digit c.isLt p.isLt) q.isLt
    have fits := block_fits s i
    unfold Block.width at fits
    omega⟩

def findBlock (s : Layout n) (K : Fin n) (f : Field) (ι : ℤ × ℤ) : Option (BlockId s) :=
  (List.finRange s.blocks.length).find? (fun i => decide ((block s i).represents K f ι))

private theorem findBlock_neg (s : Layout n) (K : Fin n) (f : Field) (ι : ℤ × ℤ) :
    findBlock s K f (-ι) = findBlock s K f ι := by
  have sign (b : Block n) : b.represents K f (-ι) ↔ b.represents K f ι := by
    simp only [Block.represents, neg_eq_iff_eq_neg, neg_neg]
    tauto
  simp [findBlock, sign]

private theorem findBlock_spec (s : Layout n) (K : Fin n) (f : Field) (ι : ℤ × ℤ)
    (i : BlockId s) (h : findBlock s K f ι = some i) : (block s i).represents K f ι :=
  of_decide_eq_true (List.find?_some (p := fun j => decide ((block s j).represents K f ι)) h)

def blockPolynomial (s : Layout n) (w : Tensor (Data s)) (i : BlockId s)
    (ι : ℤ × ℤ) (c : ℕ) : CellPoly :=
  let b := block s i
  if hc : c < b.field.components then
    ⟨b.degree, fun p q => oriented b.label ι (w (vecCoord (coefficientAddress s i ⟨c,hc⟩ p q)))⟩
  else CellPoly.zero

def polynomial (s : Layout n) (w : Tensor (Data s)) (K : Fin n) (f : Field)
    (ι : ℤ × ℤ) (c : ℕ) : CellPoly :=
  ((findBlock s K f ι).map (fun i => blockPolynomial s w i ι c)).getD CellPoly.zero

private def orbit (ι : ℤ × ℤ) : Finset (ℤ × ℤ) := {ι, -ι, labelFlip ι, -labelFlip ι}

private theorem flip_neg (ι : ℤ × ℤ) : labelFlip (-ι) = -labelFlip ι := by
  cases ι
  simp [labelFlip]
  omega

private theorem flip_flip (ι : ℤ × ℤ) : labelFlip (labelFlip ι) = ι := by
  cases ι
  simp [labelFlip]

private def representatives (s : Layout n) (K : Fin n) (f : Field) : Finset (ℤ × ℤ) :=
  ((s.blocks.filter (fun b => decide (b.cell = K ∧ b.field = f))).map Block.label).toFinset

def labels (s : Layout n) (K : Fin n) (f : Field) : Finset (ℤ × ℤ) :=
  (representatives s K f).biUnion orbit

theorem labels_closed (s : Layout n) (K : Fin n) (f : Field) {ι : ℤ × ℤ}
    (h : ι ∈ labels s K f) : -ι ∈ labels s K f ∧ labelFlip ι ∈ labels s K f := by
  obtain ⟨b, hb, h⟩ := Finset.mem_biUnion.mp h
  constructor <;> apply Finset.mem_biUnion.mpr <;> refine ⟨b, hb, ?_⟩ <;>
    simp only [orbit, Finset.mem_insert, Finset.mem_singleton] at h ⊢ <;>
    rcases h with rfl | rfl | rfl | rfl <;> simp [flip_neg, flip_flip]

theorem polynomial_off_labels (s : Layout n) (w : Tensor (Data s)) (K : Fin n) (f : Field)
    (ι : ℤ × ℤ) (h : ι ∉ labels s K f) (c : ℕ) : polynomial s w K f ι c = CellPoly.zero := by
  unfold polynomial
  cases e : findBlock s K f ι with
  | none => rfl
  | some i =>
    obtain ⟨hk, hf, hi⟩ := findBlock_spec s K f ι i e
    apply False.elim (h (Finset.mem_biUnion.mpr ⟨(block s i).label, ?_, ?_⟩))
    · exact List.mem_toFinset.mpr (List.mem_map.mpr
        ⟨block s i, List.mem_filter.mpr ⟨List.get_mem .., decide_eq_true ⟨hk,hf⟩⟩, rfl⟩)
    · simp only [orbit, Finset.mem_insert, Finset.mem_singleton]
      exact hi.elim Or.inl (fun e => Or.inr (Or.inl e))

private theorem eval_zero (K : CellBox) (p : ℝ × ℝ) : CellPoly.zero.eval K p = 0 := by
  simp [CellPoly.zero, CellPoly.eval]

theorem polynomial_conj (s : Layout n) (w : Tensor (Data s)) (K : Fin n) (f : Field)
    (ι : ℤ × ℤ) (c : ℕ) (B : CellBox) (p : ℝ × ℝ) :
    (polynomial s w K f (-ι) c).eval B p =
      starRingEnd ℂ ((polynomial s w K f ι c).eval B p) := by
  simp only [polynomial, findBlock_neg]
  cases e : findBlock s K f ι with
  | none => simp [eval_zero]
  | some i =>
    have hs := (findBlock_spec s K f ι i e).2.2
    have ho (v : ℂ) := oriented_neg (block s i).label ι (hs.imp Eq.symm Eq.symm) v
    simp only [Option.map_some, Option.getD_some]
    by_cases hc : c < (block s i).field.components
    · have read (k : ℤ × ℤ) : blockPolynomial s w i k c =
          ⟨(block s i).degree, fun p q => oriented (block s i).label k
            (w (vecCoord (coefficientAddress s i ⟨c,hc⟩ p q)))⟩ := by
        simp [blockPolynomial, hc]
      rw [read, read]
      simp only [CellPoly.eval, map_sum, map_mul, map_pow, Complex.conj_ofReal, ho]
    · simp [blockPolynomial, hc, eval_zero]

def inversePeriod (s : Layout n) (w : Tensor (Data s)) : ℝ :=
  (CellRows.endpoint (.here : Slot [Data s] _) 0).eval (.cons w .nil) (fun i => Fin.elim0 i)

def errorAddress (s : Layout n) (K : Fin n) (j : Fin 9) : Fin (Data s).shape.head! :=
  ⟨1+9*K.val+j.val, by
    have h := K.isLt
    have h' := j.isLt
    change 1+9*K.val+j.val < 1+9*n+_
    omega⟩

def errorValue (s : Layout n) (w : Tensor (Data s)) (K : Fin n) (j : Fin 9) : ℝ :=
  (w (vecCoord (errorAddress s K j))).re

def errors (s : Layout n) (w : Tensor (Data s)) (K : Fin n) : ModelErrors :=
  ⟨errorValue s w K 0, errorValue s w K 1, errorValue s w K 2, errorValue s w K 3,
    errorValue s w K 4, errorValue s w K 5, errorValue s w K 6, errorValue s w K 7,
    errorValue s w K 8⟩

private def vecField (s : Layout n) (w : Tensor (Data s)) (f : Field) : CellVecField n :=
  ⟨fun K => labels s K f, fun K ι a => polynomial s w K f ι a.val⟩

private def matField (s : Layout n) (w : Tensor (Data s)) (f : Field) : CellMatField n :=
  ⟨fun K => labels s K f, fun K ι a b => polynomial s w K f ι (3*a.val+b.val)⟩

def model (s : Layout n) (w : Tensor (Data s)) : ModelPolys n :=
  ⟨vecField s w .velocity, vecField s w .vorticity, matField s w .strain,
    matField s w .vorticityGrad, inversePeriod s w⟩

/-- Install the four polynomial fields and nine cell errors on the existing mesh. -/
def withModel (s : Layout n) (w : Tensor (Data s)) (D : CellLayerData k C nE nM)
    (count : D.mesh.count = n) : CellLayerData k C nE nM :=
  { D with
    model := cast (congrArg ModelPolys count.symm) (model s w)
    modelErrors := fun K => errors s w (K.cast count) }

private theorem vec_conj (s : Layout n) (w : Tensor (Data s)) (f : Field) (box : Fin n → CellBox) :
    (vecField s w f).IsConjugateClosed box :=
  ⟨fun K _ => labels_closed s K f, fun K ι a p => polynomial_conj s w K f ι a.val (box K) p⟩

private theorem mat_conj (s : Layout n) (w : Tensor (Data s)) (f : Field) (box : Fin n → CellBox) :
    (matField s w f).IsConjugateClosed box :=
  ⟨fun K _ => labels_closed s K f, fun K ι a b p => polynomial_conj s w K f ι (3*a.val+b.val) (box K) p⟩

private theorem value_off_labels (s : Layout n) (w : Tensor (Data s)) (f : Field)
    (box : Fin n → CellBox) (K : Fin n) (ι : ℤ × ℤ) (h : ι ∉ labels s K f)
    (a : ℕ) (σ : ℝ) (p : ℝ × ℝ) :
    labelValueAt box (fun K ι => polynomial s w K f ι a) K ι σ p = 0 := by
  have hflip : labelFlip ι ∉ labels s K f :=
    fun hi => h (flip_flip ι ▸ (labels_closed s K f hi).2)
  simp [labelValueAt, polynomial_off_labels s w K f ι h,
    polynomial_off_labels s w K f (labelFlip ι) hflip, eval_zero]

/-- The exact finite and algebraic conditions of the model tables. -/
structure ModelFacts (D : CellLayerData k C nE nM) : Prop where
  conjugate_closed : D.model.velocity.IsConjugateClosed D.mesh.box ∧ D.model.vorticity.IsConjugateClosed D.mesh.box ∧
    D.model.strain.IsConjugateClosed D.mesh.box ∧ D.model.vorticityGrad.IsConjugateClosed D.mesh.box
  velocity_off_labels : ∀ K α, α ∉ D.model.velocity.labels K → ∀ a p,
    D.model.velocity.planeValue D.mesh.box K α a p = 0
  vorticity_off_labels : ∀ K α, α ∉ D.model.vorticity.labels K → ∀ a p,
    D.model.vorticity.planeValue D.mesh.box K α a p = 0
  strain_off_labels : ∀ K α, α ∉ D.model.strain.labels K → ∀ a b p,
    D.model.strain.planeValue D.mesh.box K α a b p = 0
  vorticityGrad_off_labels : ∀ K α, α ∉ D.model.vorticityGrad.labels K → ∀ a b p,
    D.model.vorticityGrad.planeValue D.mesh.box K α a b p = 0

theorem model_facts (s : Layout n) (w : Tensor (Data s)) (D : CellLayerData k C nE nM)
    (count : D.mesh.count = n) : ModelFacts (withModel s w D count) := by
  subst n
  exact ⟨⟨vec_conj s w .velocity _, vec_conj s w .vorticity _, mat_conj s w .strain _,
      mat_conj s w .vorticityGrad _⟩,
    fun K α h a p => value_off_labels s w .velocity _ K α h a.val (frameSign a) p,
    fun K α h a p => value_off_labels s w .vorticity _ K α h a.val (frameSign a) p,
    fun K α h a b p => value_off_labels s w .strain _ K α h
      (3*a.val+b.val) (frameSign a * frameSign b) p,
    fun K α h a b p => value_off_labels s w .vorticityGrad _ K α h
      (3*a.val+b.val) (frameSign a * frameSign b) p⟩


private theorem sum_at_error (s : Layout n) (K : Fin n) (j : Fin 9)
    (f : Coord [(Data s).shape.head!] → ℝ) :
    (∑ u : Coord [(Data s).shape.head!],
      ((if (u 0).val-((1 : ℤ)+9*K.val+j.val)=0 then 1 else 0 : ℤ) : ℝ) * f u) =
      f (vecCoord (errorAddress s K j)) := by
  have read := sum_delta_vector_fin f (errorAddress s K j)
  have eq : ((errorAddress s K j).val : ℤ) = 1+9*K.val+j.val := by
    change (((1+9*K.val+j.val : ℕ)) : ℤ) = _
    push_cast
    rfl
  simp only [eq] at read
  exact read

private theorem sum_scalar (c : ℝ) : (∑ _ : Coord [], c) = c := by simp [Coord]

private theorem errorMargin_eval (s : Layout n) (w : Tensor (Data s)) (ε : ℝ) (K : Fin n) (j : Fin 9) :
    ((certificate s).conclusion.residuals.eval (.cons w (.cons (fun _ => ε) .nil))).get
      (.next .here) (pairCoord K j) = errorValue s w K j + ε := by
  change (∑ u : Coord [(Data s).shape.head!], ∑ _ : Coord [],
      ((if (u 0).val-((1 : ℤ)+9*K.val+j.val)=0 then 1 else 0 : ℤ) : ℝ) * ((w u).re+ε)) = _
  simp only [sum_scalar]
  exact sum_at_error s K j (fun u => (w u).re+ε)

private theorem passes (s : Layout n) (w : (certificate s).witness) (ε : ℝ) (hε : 0 < ε) :
    allPositive [[],[n,9]]
      ((certificate s).conclusion.residuals.eval (.cons w.val (.cons (fun _ => ε) .nil))) :=
  w.property _ (by
    unfold Region.Mem
    exact ⟨fun _ => hε, trivial⟩)

theorem layout_valid (s : Layout n) (w : (certificate s).witness) : s.valid := by
  have checked := (passes s w 1 zero_lt_one).1 (fun i => Fin.elim0 i)
  change 0 < ((if s.valid then 1 else 0 : ℤ) : ℝ) at checked
  by_contra no
  simp [no] at checked

/-- Each declared label reads its own block, including when its opposite
label is used to query it. -/
theorem representative_polynomial (s : Layout n) (w : (certificate s).witness)
    (i : BlockId s) (c : Fin (block s i).field.components) :
    let b := block s i
    polynomial s w.val b.cell b.field b.label c.val =
      ⟨b.degree, fun p q =>
        let z := w.val (vecCoord (coefficientAddress s i c p q))
        if b.label = 0 then (z.re : ℂ) else z⟩ := by
  intro b
  have existsBlock : (findBlock s b.cell b.field b.label).isSome :=
    List.find?_isSome.mpr ⟨i, List.mem_finRange i, decide_eq_true ⟨rfl,rfl,Or.inl rfl⟩⟩
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp existsBlock
  have h := findBlock_spec s b.cell b.field b.label j hj
  have eq : j = i := by
    rcases lt_trichotomy j i with lt | eq | gt
    · exact False.elim (((layout_valid s w).rel_get_of_lt lt) h)
    · exact eq
    · have rev : b.represents (block s j).cell (block s j).field (block s j).label :=
        ⟨h.1.symm, h.2.1.symm, h.2.2.elim (Or.inl ∘ Eq.symm)
          (fun e => Or.inr (by rw [e, neg_neg]))⟩
      exact False.elim (((layout_valid s w).rel_get_of_lt gt) rev)
  subst j
  unfold polynomial
  rw [hj]
  simp [blockPolynomial, oriented, b, c.isLt]

/-- All eight model errors and the inverse-period error are nonnegative. -/
theorem error_nonneg (s : Layout n) (w : (certificate s).witness) (K : Fin n) (j : Fin 9) :
    0 ≤ errorValue s w.val K j := by
  apply (nonnegative_iff_positive_slack _).mpr
  intro ε hε
  have h := (passes s w ε hε).2.1 (pairCoord K j)
  exact (errorMargin_eval s w.val ε K j) ▸ h

theorem errors_nonneg (s : Layout n) (w : (certificate s).witness) (D : CellLayerData k C nE nM)
    (count : D.mesh.count = n) (K : Fin D.mesh.count) :
    let e := (withModel s w.val D count).modelErrors K
    0 ≤ e.velocity ∧ 0 ≤ e.vorticity ∧ 0 ≤ e.strain ∧ 0 ≤ e.vorticityGrad ∧
      0 ≤ e.velocityHigh ∧ 0 ≤ e.vorticityHigh ∧ 0 ≤ e.strainHigh ∧
      0 ≤ e.vorticityGradHigh ∧ 0 ≤ e.periodInverse := by
  intro e
  let i := K.cast count
  exact ⟨error_nonneg s w i 0, error_nonneg s w i 1, error_nonneg s w i 2, error_nonneg s w i 3,
    error_nonneg s w i 4, error_nonneg s w i 5, error_nonneg s w i 6, error_nonneg s w i 7,
    error_nonneg s w i 8⟩

/-- The tested margin is the query tolerance read at the same cell as the
model errors. -/
theorem periodCheck_eval (s : Layout n) (w : Tensor (Data s)) (ε frequency : ℝ) (K : Fin n) :
    ((periodCheck s).eval (.cons w (.cons (fun _ => ε) (.cons (fun _ => frequency) .nil)))).get
      .here (vecCoord K) = (errors s w K).periodInverse - |frequency-inversePeriod s w| + ε := by
  let center := (CellRows.endpoint (.here : Slot [Data s,R0,R0] _) 0).eval
    (.cons w (.cons (fun _ => ε) (.cons (fun _ => frequency) .nil)))
  change (∑ u : Coord [(Data s).shape.head!], ∑ _ : Coord [], ∑ _ : Coord [], ∑ o : Coord [],
      ((if (u 0).val-((9 : ℤ)+9*K.val)=0 then 1 else 0 : ℤ) : ℝ) *
        ((w u).re - Real.sqrt ((frequency-center o)^2) + ε)) = _
  have e : (9 : ℤ)+9*K.val = 1+9*K.val+(8 : ℤ) := by ring
  have hCenter (o : Coord []) : center o = inversePeriod s w := by
    have h0 : 0 < (Data s).shape.head! := by
      change 0 < 1+9*n+_
      omega
    let i : Fin (Data s).shape.head! := ⟨0,h0⟩
    exact (CellRows.endpoint_eval _ _ i o).trans (CellRows.endpoint_eval _ _ i _).symm
  simp only [e,hCenter,Real.sqrt_sq_eq_abs,sum_scalar]
  exact sum_at_error s K (8 : Fin 9) (fun u => (w u).re - |frequency - inversePeriod s w| + ε)

open Breakdown.CertCell.CellCalculus (IsPeriodModel)

/-- Testing the inverse-period query on the paper parameter set is precisely
the paper's per-cell period model condition. -/
theorem period_model_iff (s : Layout n) (w : Tensor (Data s)) (D : CellLayerData k C nE nM)
    (count : D.mesh.count = n) :
    (∀ q ∈ D.cert.params, ∀ ε : ℝ, 0 < ε →
      allPositive [[n]] ((periodCheck s).eval (.cons w
        (.cons (fun _ => ε) (.cons (fun _ => 1 / D.cert.period q) .nil))))) ↔
    ∀ K, IsPeriodModel D.cert.params D.cert.period (withModel s w D count).model.periodInverse
      ((withModel s w D count).modelErrors K).periodInverse := by
  subst n
  constructor
  · intro pass K q hq
    change |1 / D.cert.period q - inversePeriod s w| ≤ (errors s w K).periodInverse
    apply sub_nonneg.mp
    apply (nonnegative_iff_positive_slack _).mpr
    intro ε hε
    have hh := (pass q hq ε hε).1 (vecCoord K)
    exact (periodCheck_eval s w ε (1 / D.cert.period q) K) ▸ hh
  · intro pass q hq ε hε
    refine ⟨fun u => ?_, trivial⟩
    let K : Fin D.mesh.count := u 0
    have hu : u = vecCoord K := by
      funext j
      exact Fin.cases rfl (fun x => Fin.elim0 x) j
    change 0 < ((periodCheck s).eval (.cons w (.cons (fun _ => ε)
      (.cons (fun _ => 1 / D.cert.period q) .nil)))).get .here u
    rw [hu, periodCheck_eval]
    exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr (pass K q hq)) hε

end
end AlpogeBuckmaster.Translation.InstanceModel
