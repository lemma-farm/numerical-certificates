import Translation.PairSurrogateNative
import Certificate.PairSurrogateNativeColumns
import Auxiliary.EntryChargeDataPairs

namespace AlpogeBuckmaster.Translation.PairSurrogate.Native

open NumericalCertificates RealNode ComplexNode TensorMap AssemblyElimination
open ComplexNode.CoordinateEvaluation
open private add from Certificate.PairSurrogateNativeBudget
open private withVars scalarSlot from NumericalCertificates.DSL
open private sumPositions lookup from NumericalCertificates.Real
noncomputable section

private theorem pass_mem (tests : List (Region P Tests)) (w : (certificate tests).witness)
    (test : Region P Tests) (mem : test ∈ tests) (ε : ℝ) (he : 0 < ε) :
    test.Mem w.val (inputs 0 0 (1/2) ε) :=
  project tests w test mem 0 0 (1/2) ε (by norm_num) he

theorem positive_of_projection (tests : List (Region P Tests)) (w : (certificate tests).witness)
    (v : TensorMap [P] [R0]) (mem : positiveScalar v ∈ tests) : 0 < scalar v w.val := by
  have pass := pass_mem tests w _ mem 1 zero_lt_one
  unfold Region.Mem at pass
  simp only [positiveScalar, pipeMaps_eval] at pass
  have baseRead : (base P).eval (.cons w.val (inputs 0 0 (1/2) 1)) = .cons w.val .nil := rfl
  rw [baseRead, scalar_eval] at pass
  exact pass.1 (fun j => Fin.elim0 j)

private theorem eval_sub {V : Kind → Type} (f : ∀ {k}, V k → Scalar k)
    (a b : Expr V .real) : (a-b).eval f = a.eval f - b.eval f := rfl

theorem weak_of_projection (tests : List (Region P Tests)) (w : (certificate tests).witness)
    (x y : TensorMap [P] [R0]) (mem : weakMargin x y ∈ tests) : scalar y w.val ≤ scalar x w.val := by
  apply sub_nonneg.mp
  apply (nonnegative_iff_positive_slack _).mpr
  intro ε he
  have pass := pass_mem tests w _ mem ε he
  unfold Region.Mem at pass
  simp only [weakMargin, pipeMaps_eval, pairMaps_eval] at pass
  have baseRead : (base P).eval (.cons w.val (inputs 0 0 (1/2) ε)) = .cons w.val .nil := rfl
  have slackRead : (roundoff P).eval (.cons w.val (inputs 0 0 (1/2) ε)) =
      .cons (fun _ => ε) .nil := rfl
  rw [baseRead, scalar_eval x, scalar_eval y, slackRead] at pass
  have margin := pass.1 (fun j => Fin.elim0 j)
  simp only [withVars, scalarSlot, Step.eval, Expr.eval, eval_sub,
    selectTensors, sumPositions, lookup, Tuple.get, Tuple.append] at margin
  simpa [Coord] using margin

theorem scalar_vector_entry (v : TensorMap [P] [Vec n]) (w : Tensor P) (i : Fin n) :
    scalar (v.pipeMaps (vectorEntry n i)) w = read v w (vecCoord i) := by
  unfold scalar read
  rw [pipeMaps_eval, read_eval v]
  change (∑ j : Coord [n], (ComplexNode.CoordinateEvaluation.gate (axis j) i : ℝ) * read v w j) = _
  calc
    _ = ∑ j : Coord [n], read v w j * (ComplexNode.CoordinateEvaluation.gate i (axis j) : ℝ) := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : axis j = i
      · rw [gate_cast, gate_cast, ite_eq_left h, ite_eq_left h.symm, one_mul, mul_one]
      · rw [gate_cast, gate_cast, ite_eq_right h, ite_eq_right (Ne.symm h), zero_mul, mul_zero]
    _ = _ := sum_gate_vec (read v w) i

@[simp] theorem scalar_zero (w : Tensor P) : scalar (zeroScalar (P := P)) w = 0 := rfl

private theorem add_eval (a b : ℝ) :
    add.eval (.cons (fun _ => a) (.cons (fun _ => b) .nil)) = .cons (fun _ => a+b) .nil := by
  apply congrArg (fun v : Tensor R0 => Tuple.cons v .nil)
  funext o
  simp [Step.eval, withVars, scalarSlot, sumPositions, Expr.eval, lookup, Tuple.get,
    selectTensors]

theorem scalar_total (xs : List (TensorMap [P] [R0])) (w : Tensor P) :
    scalar (total xs) w = (xs.map (fun x => scalar x w)).sum := by
  induction xs with
  | nil => rfl
  | cons x tail ih =>
    have val : ((x.pairMaps (total tail)).pipeMaps add).eval (.cons w .nil) =
        .cons (fun _ => scalar x w + scalar (total tail) w) .nil := by
      rw [pipeMaps_eval, pairMaps_eval, scalar_eval x, scalar_eval (total tail)]
      exact add_eval _ _
    change (((x.pairMaps (total tail)).pipeMaps add).eval (.cons w .nil)).get .here (fun j => Fin.elim0 j) = _
    rw [val]
    change scalar x w + scalar (total tail) w = _
    simpa only [List.map_cons, List.sum_cons] using congrArg (scalar x w + ·) ih

theorem scalar_divideCost (x t : TensorMap [P] [R0]) (w : Tensor P) :
    scalar ((x.pairMaps t).pipeMaps divideCost) w = (4*scalar t w)⁻¹*scalar x w := by
  unfold scalar read
  rw [pipeMaps_eval, pairMaps_eval, scalar_eval x, scalar_eval t]
  change (∑ _ : Coord [], ∑ _ : Coord [], scalar x w / (4*scalar t w)) = _
  simp [div_eq_mul_inv, mul_comm, Tuple.get]

theorem weakTable_one (x : ℝ) (hx : 0 ≤ x) : Passes (weakTable 1) (fun _ => x) := by
  intro args hp
  cases args with
  | cons ε rest =>
    cases rest
    let o : Coord [] := fun j => Fin.elim0 j
    have eq : ε = fun _ => ε o := by
      funext c
      exact congrArg ε (funext fun j => Fin.elim0 j)
    rw [eq] at hp ⊢
    unfold Region.Mem at hp ⊢
    refine ⟨fun u => ?_, trivial⟩
    change 0 < ∑ j : Coord [1], ∑ _ : Coord [], (x+ε o)*(ComplexNode.CoordinateEvaluation.gate (axis u) (axis j) : ℝ)
    simp only [sum_scalar, sum_gate_vec]
    exact add_pos_of_nonneg_of_pos hx (hp.1 o)

end
end AlpogeBuckmaster.Translation.PairSurrogate.Native
