module

public import NumericalCertificates.DSL
public import NumericalCertificates.Real

/-! Denotation of composition for NumericalCertificates tensor programs. -/

@[expose] public section

namespace NumericalCertificates

namespace TensorMap

abbrev Agrees (r : Ren Γ Δ) (a : Tuple Tensor Γ) (b : Tuple Tensor Δ) :=
  ∀ {t} (i : Slot Γ t), b.get (r i) = a.get i

theorem selected_rename (r : Ren Γ Δ) (a : Tuple Tensor Γ) (b : Tuple Tensor Δ)
    (h : Agrees r a b) (refs : Tuple (Slot Γ) ts) :
    selectTensors b (renameRefs r refs) = selectTensors a refs := by
  induction refs with
  | nil => rfl
  | cons i rest ih => simp only [renameRefs, selectTensors, h i, ih]

private theorem renamed_step (r : Ren Γ Δ) (a : Tuple Tensor Γ) (b : Tuple Tensor Δ)
    (h : Agrees r a b) (st : Step Γ t) : (renameStep r st).eval b = st.eval a := by
  cases st with
  | range => rfl
  | sum refs body =>
    simp only [renameStep, Step.eval, selected_rename r a b h refs]

private theorem inline_eval (m : TensorMap Γ ts) (r : Ren Γ Δ)
    (a : Tuple Tensor Γ) (b : Tuple Tensor Δ) (h : Agrees r a b)
    (cont : ∀ {Ξ}, Ren Δ Ξ → Tuple (Slot Ξ) ts → TensorMap Ξ outs)
    (finish : Tuple Tensor ts → Tuple Tensor outs)
    (hc : ∀ {Ξ} (e : Ren Δ Ξ) refs (ctx : Tuple Tensor Ξ), Agrees e b ctx →
      (cont e refs).eval ctx = finish (selectTensors ctx refs)) :
    (inlineMap r m cont).eval b = finish (m.eval a) := by
  induction m generalizing Δ with
  | ret refs =>
    change (cont (fun i => i) (renameRefs r refs)).eval b = _
    rw [hc _ _ _ (fun _ => rfl), selected_rename r a b h]
    rfl
  | bind st tail ih =>
    change (inlineMap (liftRen r) tail _).eval (.cons ((renameStep r st).eval b) b) =
      finish (tail.eval (.cons (st.eval a) a))
    apply ih
    · intro t i
      cases i with
      | here => exact renamed_step r a b h st
      | next i => exact h i
    · intro Ξ e refs ctx he
      apply hc
      intro t i
      exact he (.next i)

private theorem select_get (env : Tuple Tensor Γ) (refs : Tuple (Slot Γ) ts) (i : Slot ts t) :
    (selectTensors env refs).get i = env.get (refs.get i) := by
  induction refs with
  | nil => cases i
  | cons j rest ih => cases i with
    | here => rfl
    | next i => exact ih i

theorem pipeMaps_eval (f : TensorMap Γ Δ) (g : TensorMap Δ Θ) (env : Tuple Tensor Γ) :
    (pipeMaps f g).eval env = g.eval (f.eval env) := by
  apply inline_eval f (fun i => i) env env (fun _ => rfl) _ (fun x => g.eval x)
  intro Ξ _ refs ctx _
  apply inline_eval g (fun i => refs.get i) (selectTensors ctx refs) ctx
    (fun i => (select_get ctx refs i).symm) _ id
  intros
  rfl

private theorem select_append (env : Tuple Tensor Γ) (xs : Tuple (Slot Γ) Δ) (ys : Tuple (Slot Γ) Θ) :
    selectTensors env (xs.append ys) = (selectTensors env xs).append (selectTensors env ys) := by
  induction xs with
  | nil => rfl
  | cons i rest ih => simp only [selectTensors, Tuple.append, ih]

theorem pairMaps_eval (f : TensorMap Γ Δ) (g : TensorMap Γ Θ) (env : Tuple Tensor Γ) :
    (pairMaps f g).eval env = (f.eval env).append (g.eval env) := by
  apply inline_eval f (fun i => i) env env (fun _ => rfl) _ (fun xs => xs.append (g.eval env))
  intro Ξ r xs ctx hr
  apply inline_eval g r env ctx hr _ (fun ys => (selectTensors ctx xs).append ys)
  intro Ξ' e ys ctx' he
  change selectTensors ctx' ((renameRefs e xs).append ys) = _
  rw [select_append, selected_rename e ctx ctx' he]

end TensorMap

abbrev sig (ss : List Shape) := ss.map fun s => (⟨.real, s⟩ : TensorTy)

theorem allPositive_append (s t : List Shape) (x : Tuple Tensor (sig s)) (y : Tuple Tensor (sig t)) :
    allPositive (s++t) (cast (by simp [sig]) (x.append y)) ↔ allPositive s x ∧ allPositive t y := by
  induction s with
  | nil => cases x; simp [allPositive, Tuple.append, sig]
  | cons a s ih =>
    cases x with
    | cons v vs =>
      have h : sig s ++ sig t = sig (s++t) := by simp [sig]
      have cons_cast {ts us : List TensorTy} (e : ts = us) (w : Tuple Tensor ts) :
          cast (congrArg (fun c => Tuple Tensor (⟨.real, a⟩ :: c)) e) (Tuple.cons v w) =
            Tuple.cons v (cast (congrArg (Tuple Tensor) e) w) := by cases e; rfl
      change allPositive (a :: (s++t)) (cast _ (Tuple.cons v (vs.append y))) ↔ _
      rw [cons_cast h]
      simp only [allPositive, ih, and_assoc]

theorem Region.inter_mem (a b : Region P T) (w : Tensor P) (x : Tuple Tensor T) :
    (a.inter b).Mem w x ↔ a.Mem w x ∧ b.Mem w x := by
  have run_cast {u v : List TensorTy} (h : u = v) (m : TensorMap (P :: T) u) :
      (cast (congrArg (TensorMap (P :: T)) h) m).eval (.cons w x) =
        cast (congrArg (Tuple Tensor) h) (m.eval (.cons w x)) := by cases h; rfl
  have e : sig a.shapes ++ sig b.shapes = sig (a.shapes ++ b.shapes) := by simp [sig]
  change allPositive (a.shapes++b.shapes) ((cast (congrArg (TensorMap (P :: T)) e)
    (TensorMap.pairMaps a.residuals b.residuals)).eval (.cons w x)) ↔ _
  rw [run_cast e, TensorMap.pairMaps_eval]
  apply allPositive_append

end NumericalCertificates
