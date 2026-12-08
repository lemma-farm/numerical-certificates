import Certificate.TreeCandidatePack
import NumericalCertificates.Auxiliary
import Batteries.Tactic.OpenPrivate

namespace AlpogeBuckmaster.Translation.TreeCandidate.Packed
open NumericalCertificates RealNode ComplexNode
open private intSum from Certificate.TreeCandidatePack
open private lookup from NumericalCertificates.Real

noncomputable section

private theorem eval_intSum (f : Fin n → Expr V .int) (v : ∀ {k}, V k → Scalar k) :
    (intSum n f).eval v = ∑ i, (f i).eval v := by
  unfold intSum
  have fold (l : List (Fin n)) (a : Expr V .int) :
      (l.foldl (fun sum i => sum + f i) a).eval v = a.eval v + (l.map fun i => (f i).eval v).sum := by
    induction l generalizing a with
    | nil => simp
    | cons i l ih => simp only [List.foldl_cons,ih,Expr.eval,List.map_cons,List.sum_cons,add_assoc]
  simp only [fold,Expr.eval,← List.ofFn_id,List.map_ofFn,List.sum_ofFn,Function.comp_apply,id_eq]
  change (0 : ℤ) + _ = _
  exact zero_add _

theorem intVector_read (f : Fin n → ℤ) (w : Tensor (CVec total)) :
    ((intVector f).eval (.cons w .nil)).get .here = fun o => f (o 0) := by
  funext o
  change (intSum n (fun a => .mul (.delta (.sub (.var (.outputAxis 0)) (.integer a.val)))
    (.integer (f a)))).eval (lookup o .nil .nil) = f (o 0)
  rw [eval_intSum]
  let i : Fin n := o 0
  change (∑ a : Fin n, (if (i.val : ℤ)-a.val=0 then 1 else 0) * f a) = f i
  simp [sub_eq_zero, Fin.ext_iff.symm, ite_mul]

theorem intVector_eval (f : Fin n → ℤ) (w : Tensor (CVec total)) :
    (intVector f).eval (.cons w .nil) = .cons (fun o => f (o 0)) .nil := by
  have h := intVector_read f w
  cases e : (intVector f).eval (.cons w .nil) with
  | cons a tail =>
    cases tail
    rw [e] at h
    exact congrArg (fun a : Tensor (Flags n) => Tuple.cons a .nil) h

end
end AlpogeBuckmaster.Translation.TreeCandidate.Packed
