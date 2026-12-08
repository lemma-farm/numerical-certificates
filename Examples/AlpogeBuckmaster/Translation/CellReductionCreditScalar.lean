import Translation.CreditEvalChecks
import Auxiliary.CellMesh

namespace AlpogeBuckmaster.Translation.CellReductionCredit
open NumericalCertificates RealNode
open private member_of_fold from Auxiliary.CellMesh
open TensorMap (pipeMaps_eval pairMaps_eval)
noncomputable section

abbrev ScalarMap (P : TensorTy) := TensorMap [P] [R0]

def scalarCoord : Coord [] := fun i => i.elim0

def scalarAt (f : ScalarMap P) (w : Tensor P) : ℝ := (f.eval (.cons w .nil)).get .here scalarCoord

theorem scalarAt_eval (f : ScalarMap P) (w : Tensor P) :
    f.eval (.cons w .nil) = .cons (fun _ => scalarAt f w) .nil := by
  unfold scalarAt
  cases f.eval (.cons w .nil) with
  | cons r rs =>
    cases rs
    congr 1
    funext o
    apply congrArg r
    funext i
    exact i.elim0

private def scalarLift (f : ScalarMap P) : TensorMap [P,R0] [R0] :=
  (TensorMap.ret (.cons .here .nil)).pipeMaps f

private def scalarSlack : TensorMap [P,R0] [R0] := .ret (.cons (.next .here) .nil)

private theorem scalarLift_eval (f : ScalarMap P) (w : Tensor P) (ε : ℝ) :
    (scalarLift f).eval (.cons w (.cons (fun _ => ε) .nil)) =
      .cons (fun _ => scalarAt f w) .nil := by
  rw [scalarLift,pipeMaps_eval]
  exact scalarAt_eval f w

private theorem scalarPositive (out : Tuple Tensor [R0]) (h : allPositive [[]] out) :
    0 < out.get .here scalarCoord := by
  cases out with
  | cons a tail => exact h.1 scalarCoord

def constant (i : ℤ) : ScalarMap P := tensorMap [_w] =>
  letTensor r : R0 := ∑ᵀ over [] => Expr.toReal (.integer i);
  yieldTensors [r]

@[simp] theorem constant_eval (w : Tensor P) (i : ℤ) : scalarAt (constant i) w = i := rfl

def weak (a b : ScalarMap P) : Region P [R0] :=
  ⟨[[]], ((scalarLift a).pairMaps ((scalarLift b).pairMaps scalarSlack)).pipeMaps CreditEval.weakOrder⟩

def positive (a : ScalarMap P) : Region P [R0] :=
  ⟨[[]],scalarLift a⟩

def flag (b : Bool) : Region P [R0] :=
  positive (constant (if b then 1 else 0))

def scalarCertificate (rs : List (Region P [R0])) : Certificate P [R0] where
  premise := ⟨[[]],scalarSlack⟩
  conclusion := rs.foldr Region.inter ⟨[],.ret .nil⟩

attribute [local irreducible] Region.Mem

theorem scalar_region (rs : List (Region P [R0])) (w : (scalarCertificate rs).witness)
    {r : Region P [R0]} (hr : r ∈ rs) (ε : ℝ) (he : 0 < ε) :
    r.Mem w.val (.cons (fun _ => ε) .nil) := by
  have h : (scalarCertificate rs).premise.Mem w.val (.cons (fun _ => ε) .nil) := by
    unfold scalarCertificate Region.Mem
    exact ⟨fun _ => he,trivial⟩
  exact member_of_fold rs _ _ _ (w.property _ h) r hr

theorem weak_of_witness (rs : List (Region P [R0])) (w : (scalarCertificate rs).witness)
    (a b : ScalarMap P) (hr : weak a b ∈ rs) :
    CreditEval.WeakOrder (scalarAt a w.val) (scalarAt b w.val) := by
  intro ε he
  have h := scalar_region rs w hr ε he
  unfold Region.Mem at h
  simp only [weak,pipeMaps_eval,pairMaps_eval,scalarLift_eval] at h
  exact scalarPositive _ h

theorem equal_of_witness (rs : List (Region P [R0])) (w : (scalarCertificate rs).witness)
    (a b : ScalarMap P) (hr : weak a b ∈ rs) (hs : weak b a ∈ rs) :
    CreditEval.RealEqual (scalarAt a w.val) (scalarAt b w.val) :=
  ⟨weak_of_witness rs w a b hr,weak_of_witness rs w b a hs⟩

theorem positive_of_witness (rs : List (Region P [R0])) (w : (scalarCertificate rs).witness)
    (a : ScalarMap P) (hr : positive a ∈ rs) : 0 < scalarAt a w.val := by
  have h := scalar_region rs w hr 1 zero_lt_one
  unfold Region.Mem at h
  simp only [positive,scalarLift_eval] at h
  exact h.1 scalarCoord

theorem flag_of_witness (rs : List (Region P [R0])) (w : (scalarCertificate rs).witness)
    (b : Bool) (hr : flag b ∈ rs) : b = true := by
  have h := positive_of_witness rs w _ hr
  cases b <;> simp at h ⊢

end
end AlpogeBuckmaster.Translation.CellReductionCredit
