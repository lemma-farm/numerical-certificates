import Translation.RowValues
import Auxiliary.GramForm

namespace AlpogeBuckmaster.Translation.RowFamily
open Matrix NumericalCertificates Breakdown.CertCell CellPolynomials ComplexNode
open scoped ComplexOrder
noncomputable section

def gramTensor (s : Layout n) (w : Tensor (Data s)) (b : BlockId s) : Tensor (CMat (block s b).tests (block s b).tests) :=
  let B := block s b
  let K := CellMesh.decodeBox (meshData s w) B.cell
  ((CellPolynomials.testBlockMatrix B.tests B.degree B.degree).eval
    (.cons (blockCoefficients s w b) (.cons (fun _ => K.r₁) (.cons (fun _ => K.r₂)
      (.cons (fun _ => K.z₁) (.cons (fun _ => K.z₂) .nil)))))).get .here

theorem blockArgs_eval (s : Layout n) (w : Tensor (Data s)) (b : BlockId s) (ε r z : Tensor R0)
    (v : Tensor (CVec ((s.blocks.map Block.tests).sum))) :
    let B := block s b
    let K := CellMesh.decodeBox (meshData s w) B.cell
    (blockArgs s B (blockOffset s b)).eval (.cons w (.cons ε (.cons r (.cons z (.cons v .nil))))) =
      .cons (blockCoefficients s w b) (.cons (fun _ => K.r₁) (.cons (fun _ => K.r₂)
        (.cons (fun _ => K.z₁) (.cons (fun _ => K.z₂) (.cons ε (.cons r (.cons z
          (.cons ((takePrefix (k := B.tests) (.here : Slot [CVec ((s.blocks.map Block.tests).sum)] _)).eval
            (.cons v .nil)) .nil)))))))) := by
  intro B K
  simp only [K,CellMesh.decodeBox,meshData_wall]
  rfl

private theorem append_one (x : Tuple Tensor [a]) (y : Tuple Tensor [b]) :
    x.append y = .cons (x.get .here) y := by
  cases x with | cons _ tail => cases tail; rfl

set_option maxHeartbeats 1600000 in
private theorem gramCheck_run (b : Block n) (a : Tensor (CellRows.Coeff b.tests b.degree))
    (l h bot top : ℝ) (ε r z : Tensor R0) (v : Tensor (CVec b.tests)) :
    let env := Tuple.cons a (.cons (fun _ => l) (.cons (fun _ => h) (.cons (fun _ => bot)
      (.cons (fun _ => top) (.cons ε (.cons r (.cons z (.cons v .nil))))))))
    (CellRows.gramCheck b.tests b.degree).eval env =
      (CellRows.gramMargin b.tests).eval (.cons (((CellPolynomials.testBlockMatrix b.tests b.degree b.degree).eval
        (.cons a (.cons (fun _ => l) (.cons (fun _ => h) (.cons (fun _ => bot) (.cons (fun _ => top) .nil)))))).get .here)
        (.cons v .nil)) := by
  intro env
  simp only [CellRows.gramCheck,TensorMap.pipeMaps_eval,TensorMap.pairMaps_eval]
  apply congrArg (CellRows.gramMargin b.tests).eval
  rw [append_one]
  rfl

def gramMatrix (s : Layout n) (w : Tensor (Data s)) (b : BlockId s) :
    Matrix (Fin (block s b).tests) (Fin (block s b).tests) ℂ :=
  fun i j => gramTensor s w b (pairCoord i j)

private theorem gramMatrix_eq (s : Layout n) (w : (certificate s).witness) (b : BlockId s) :
    let B := block s b
    let e := (finCongr (representative_count s w b)).symm
    gramMatrix s w.val b = ((decodeRows s w.val).testBlockMatrix
      (CellMesh.decodeBox (meshData s w.val)) B.cell B.label).submatrix e e := by
  intro B e
  exact funext fun i => funext fun j => representative_gram s w b i j

private def prefixVector (v : Tensor (CVec m)) (k : ℕ) : Tensor (CVec k) :=
  (takePrefix (k := k) (.here : Slot [CVec m] _)).eval (.cons v .nil)

private theorem prefix_onto (hk : k ≤ m) (x : Fin k → ℂ) :
    ∃ v : Tensor (CVec m), (fun i => prefixVector v k (vecCoord i)) = x := by
  let v : Tensor (CVec m) := fun u => if h : (u 0).val < k then x ⟨(u 0).val,h⟩ else 0
  refine ⟨v,funext fun i => ?_⟩
  rw [show prefixVector v k (vecCoord i) = v (vecCoord (i.castLE hk)) from takePrefix_eval _ _ hk i]
  simp [v,vecCoord,i.isLt]

private theorem margin_run (s : Layout n) (w : Tensor (Data s)) (b : BlockId s)
    (v : Tensor (CVec ((s.blocks.map Block.tests).sum))) (o : Coord []) :
    let B := block s b
    let input : Tuple Tensor (Tests s) :=
      .cons (fun _ => 1) (.cons (fun _ => 0) (.cons (fun _ => 0) (.cons v .nil)))
    let env := (blockArgs s B (blockOffset s b)).eval (.cons w input)
    let x := fun i => prefixVector v B.tests (vecCoord i)
    ((CellRows.gramCheck B.tests B.degree).eval env).get .here o =
      (star x ⬝ᵥ gramMatrix s w b *ᵥ x).re + |1-CellRows.vectorSquare x| := by
  intro B input env x
  have he := blockArgs_eval s w b (fun _ => 1) (fun _ => 0) (fun _ => 0) v
  dsimp only [env,input]
  rw [he, gramCheck_run]
  exact CellRows.gramMargin_eval (gramTensor s w b) (prefixVector v B.tests) o

private def unitInput (s : Layout n) (v : Tensor (CVec ((s.blocks.map Block.tests).sum))) : Tuple Tensor (Tests s) :=
  .cons (fun _ => 1) (.cons (fun _ => 0) (.cons (fun _ => 0) (.cons v .nil)))

private theorem unit_mem (s : Layout n) (w : Tensor (Data s)) (v) :
    (certificate s).premise.Mem w (unitInput s v) := ⟨fun _ => zero_lt_one,trivial⟩

attribute [local irreducible] Region.Mem TensorMap.eval
private theorem margin_positive (s : Layout n) (w : (certificate s).witness) (b : BlockId s)
    (x : Fin (block s b).tests → ℂ) :
    0 < (star x ⬝ᵥ gramMatrix s w.val b *ᵥ x).re + |1-CellRows.vectorSquare x| := by
  let B := block s b
  have split : s.blocks = s.blocks.take b.val ++ B :: s.blocks.drop (b.val+1) := by
    change s.blocks = s.blocks.take b.val ++ s.blocks[b.val] :: _
    rw [List.getElem_cons_drop, List.take_append_drop]
  have hsize : B.tests ≤ (s.blocks.map Block.tests).sum := by
    conv_rhs => rw [split,List.map_append,List.sum_append,List.map_cons,List.sum_cons]
    omega
  obtain ⟨v,hv⟩ := prefix_onto hsize x
  let o : Coord [] := fun i => Fin.elim0 i
  have check := checked_block s w _ _ _ split (unitInput s v) (unit_mem s w.val v)
  have pass := (checked_outputs s B (blockOffset s b) w.val (unitInput s v) o check).2.1
  have eq := margin_run s w.val b v o
  rw [← hv]
  exact lt_of_lt_of_eq pass eq

/-- Full Gram positivity at a representative label, using every local test vector. -/
theorem block_gram_posDef (s : Layout n) (w : (certificate s).witness) (b : BlockId s) :
    (gramMatrix s w.val b).PosDef := by
  refine CellRows.posDef_of_gramMargin _ ?_ (margin_positive s w b)
  rw [gramMatrix_eq s w b]
  exact (testBlockMatrix_hermitian ..).submatrix _

private theorem representative_posDef (s : Layout n) (w : (certificate s).witness) (b : BlockId s) :
    let B := block s b
    ((decodeRows s w.val).testBlockMatrix (CellMesh.decodeBox (meshData s w.val)) B.cell B.label).PosDef := by
  intro B
  let e := finCongr (representative_count s w b)
  have h := (block_gram_posDef s w b).submatrix e.injective
  convert h using 1
  ext i j
  exact (representative_gram s w b (e i) (e j)).symm

private theorem flip_posDef (s : Layout n) (w : Tensor (Data s)) (cell : Fin n) (k : CellMesh.Key) :
    let R := decodeRows s w
    let box := CellMesh.decodeBox (meshData s w)
    (R.testBlockMatrix box cell k).PosDef → (R.testBlockMatrix box cell (-k)).PosDef := by
  intro R box h
  let e := finCongr (signed_weight_count s w cell k).2
  have ht := h.transpose.submatrix e.injective
  convert ht using 1
  ext i j
  unfold RowValues.testBlockMatrix
  simp only [Matrix.submatrix_apply]
  apply MeasureTheory.integral_congr_ae
  filter_upwards with p
  congr 1
  apply Finset.sum_congr rfl
  intro c _
  rw [tests_conj s w cell k j.val c p, tests_conj s w cell k i.val c p]
  simp [e,mul_comm]
  rfl

/-- Full block positivity for every tested cell and label, obtained from the single
row-family witness. Opposite labels use the transpose of the representative Gram matrix. -/
theorem tested_gram_posDef (s : Layout n) (w : (certificate s).witness) (cell : Fin n) (k : CellMesh.Key)
    (hk : k ∈ (s.mesh.cells cell).tested) :
    ((decodeRows s w.val).testBlockMatrix (CellMesh.decodeBox (meshData s w.val)) cell k).PosDef := by
  obtain ⟨b,hb,rep⟩ := (layout_valid s w).2.2.1 cell k hk
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp hb
  change block s i = b at hi
  subst b
  obtain ⟨rfl,h | h⟩ := rep
  · subst k
    exact representative_posDef s w i
  · subst k
    exact flip_posDef s w.val _ _ (representative_posDef s w i)

end
end AlpogeBuckmaster.Translation.RowFamily
