import Mathlib.Logic.Equiv.Fin.Basic
import NumericalCertificates.Auxiliary.Compose
import NumericalCertificates.Auxiliary.Coordinates
import NumericalCertificates.Auxiliary.IntegerTable

/-! Physical fields shared by the Evans certificate's projected local contracts. -/

namespace NonUniqueEuler.Verify.Contract

open NumericalCertificates TensorMap

/-- The ordering and assignment of contour queries to cells is fixed separately.
Only the arities are needed to lay out the global witness. -/
structure Layout where
  cells : Nat
  vertices : Nat
  queries : Nat
  steps : Nat
  order : Nat

inductive Expansion where
  | point
  | whole
  deriving DecidableEq

def Expansion.index : Expansion → Fin 2
  | .point => 0
  | .whole => 1

inductive Jet where
  | denominator
  | reciprocal
  | potential
  | solution
  deriving DecidableEq

def Jet.index : Jet → Fin 4
  | .denominator => 0
  | .reciprocal => 1
  | .potential => 2
  | .solution => 3

abbrev Face := Fin 4
abbrev StateFace := Fin 8

/-- A rectangular box's face order is real lower, real upper, imaginary lower,
imaginary upper. A state puts the value faces first and the slope faces second. -/
def valueFace (f : Face) : StateFace := f.castAdd 4
def slopeFace (f : Face) : StateFace := f.natAdd 4

private abbrev StepField (l : Layout) := Fin 20 ⊕ (Fin 2 × Fin 4 × Fin (l.order + 2) × Face)

/-- The four banks hold cell coordinates, contour vertices, per-query data and Taylor rows. -/
abbrev Field (l : Layout) :=
  ((Fin l.cells × Fin 6) ⊕ Fin l.vertices) ⊕
    ((Fin l.queries × Fin 17) ⊕ (Fin l.queries × Fin l.steps × StepField l))

def Layout.slots (l : Layout) : Nat :=
  (l.cells * 6 + l.vertices) +
    (l.queries * 17 + l.queries * (l.steps * (20 + 2 * (4 * ((l.order + 2) * 4)))))

def Layout.fieldIndex (l : Layout) : Field l ≃ Fin l.slots :=
  let jets := (Equiv.prodCongr (Equiv.refl (Fin 4)) finProdFinEquiv).trans finProdFinEquiv
  let both := (Equiv.prodCongr (Equiv.refl (Fin 2)) jets).trans finProdFinEquiv
  let fields := (Equiv.sumCongr (Equiv.refl (Fin 20)) both).trans finSumFinEquiv
  let steps := (Equiv.prodCongr (Equiv.refl (Fin l.steps)) fields).trans finProdFinEquiv
  let querySteps := (Equiv.prodCongr (Equiv.refl (Fin l.queries)) steps).trans finProdFinEquiv
  let cellBank := (Equiv.sumCongr finProdFinEquiv (Equiv.refl (Fin l.vertices))).trans finSumFinEquiv
  let queryBank := (Equiv.sumCongr finProdFinEquiv querySteps).trans finSumFinEquiv
  (Equiv.sumCongr cellBank queryBank).trans finSumFinEquiv

namespace Field

/-- Cell coordinates are `Glo, Ghi, x0, x1, y0, y1`. -/
def cell {l : Layout} (c : Fin l.cells) (j : Fin 6) : Field l := .inl (.inl (c, j))

def vertex {l : Layout} (i : Fin l.vertices) : Field l := .inl (.inr i)

private def query {l : Layout} (q : Fin l.queries) (j : Fin 17) : Field l := .inr (.inl (q, j))

def lambda {l : Layout} (q : Fin l.queries) (f : Face) : Field l := query q (f.castAdd 13)

def tolerance {l : Layout} (q : Fin l.queries) : Field l := query q 4

def initial {l : Layout} (q : Fin l.queries) (f : StateFace) : Field l :=
  query q ((f.natAdd 5).castAdd 4)

def finalEvans {l : Layout} (q : Fin l.queries) (f : Face) : Field l := query q (f.natAdd 13)

private def step {l : Layout} (q : Fin l.queries) (i : Fin l.steps) (f : StepField l) : Field l :=
  .inr (.inr (q, i, f))

def successor {l : Layout} (q : Fin l.queries) (i : Fin l.steps) (f : StateFace) : Field l :=
  step q i (.inl (f.castAdd 12))

def prior {l : Layout} (q : Fin l.queries) (i : Fin l.steps) (f : StateFace) : Field l :=
  step q i (.inl ((f.natAdd 8).castAdd 4))

/-- Coefficient bound, Gronwall weight, initial value norm, initial slope norm. -/
def gronwall {l : Layout} (q : Fin l.queries) (i : Fin l.steps) (j : Fin 4) : Field l :=
  step q i (.inl (j.natAdd 16))

def jet {l : Layout} (q : Fin l.queries) (i : Fin l.steps) (e : Expansion) (j : Jet)
    (k : Fin (l.order + 2)) (f : Face) : Field l :=
  step q i (.inr (e.index, j.index, k, f))

/-- The first predecessor is the query's left-tail enclosure. Every other predecessor
is the preceding link's actual successor. -/
def predecessor {l : Layout} (q : Fin l.queries) (i : Fin l.steps) (f : StateFace) : Field l :=
  if h : i.val = 0 then initial q f
  else successor q ⟨i.val - 1, by omega⟩ f

/-- The first two solution coefficients share the initial state or the whole-step prior. -/
def solution {l : Layout} (q : Fin l.queries) (i : Fin l.steps) (e : Expansion)
    (k : Fin (l.order + 2)) (f : Face) : Field l :=
  let state := match e with | .point => predecessor q i | .whole => prior q i
  if k.val = 0 then state (valueFace f)
  else if k.val = 1 then state (slopeFace f)
  else jet q i e .solution k f

/-- The input to the right tail is the last successor (or the initial state on an empty grid). -/
def terminal {l : Layout} (q : Fin l.queries) (f : StateFace) : Field l :=
  if h : 0 < l.steps then successor q ⟨l.steps - 1, by omega⟩ f else initial q f

end Field

/-- Two integer entries per rational field, the numerator followed by denominator. -/
abbrev Master (l : Layout) : TensorTy := ⟨.int, [l.slots * 2]⟩

def masterIndex {l : Layout} (field : Field l) (part : Fin 2) : Fin (l.slots * 2) :=
  finProdFinEquiv (l.fieldIndex field, part)

def vectorCoord {n : Nat} (i : Fin n) : Coord [n] := Fin.cases i (fun j => j.elim0)

def readInt {l : Layout} (w : Tensor (Master l)) (field : Field l) (part : Fin 2) : Int :=
  w (vectorCoord (masterIndex field part))

noncomputable def read {l : Layout} (w : Tensor (Master l)) (field : Field l) : Real :=
  (readInt w field 0 : Real) / (readInt w field 1 : Real)

def readRat {l : Layout} (w : Tensor (Master l)) (field : Field l) : Rat :=
  (readInt w field 0 : Rat) / (readInt w field 1 : Rat)

@[simp, norm_cast] theorem readRat_cast {l : Layout} (w : Tensor (Master l)) (field : Field l) :
    (readRat w field : Real) = read w field := by
  simp [readRat, read]

def write {l : Layout} (fields : Field l → Fin 2 → Int) : Tensor (Master l) := fun i =>
  let (field, part) := finProdFinEquiv.symm (i 0)
  fields (l.fieldIndex.symm field) part

@[simp] theorem readInt_write {l : Layout} (fields : Field l → Fin 2 → Int)
    (field : Field l) (part : Fin 2) : readInt (write fields) field part = fields field part := by
  simp [readInt, write, vectorCoord, masterIndex]

private def sumExpr {α : Type} {V : Kind → Type} (xs : List α)
    (f : α → Expr V .int) : Expr V .int :=
  xs.foldr (fun a z => f a + z) 0

private theorem sumExpr_eval {α : Type} {V : Kind → Type} (xs : List α)
    (f : α → Expr V .int) (env : ∀ {k}, V k → Scalar k) :
    (sumExpr xs f).eval env = (xs.map (fun x => (f x).eval env)).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change (f a).eval env + (sumExpr xs f).eval env = _
    rw [ih]
    rfl

private theorem subExpr_eval {V : Kind → Type} (x y : Expr V .int)
    (env : ∀ {k}, V k → Scalar k) : (x - y).eval env = x.eval env - y.eval env := rfl

private def axisEncode {s : Shape} {V : Kind → Type}
    (getAxis : Fin s.length → Expr V .int) (c : Coord s) : Expr V .int :=
  (List.finRange s.length).foldr (fun a acc => indexEq (getAxis a) (.integer (c a).val) * acc) 1

private theorem axisEncode_eval {s : Shape} {V : Kind → Type}
    (getAxis : Fin s.length → Expr V .int) (c d : Coord s)
    (env : ∀ {k}, V k → Scalar k) (h : ∀ a, (getAxis a).eval env = (d a).val) :
    (axisEncode getAxis c).eval env = if d = c then 1 else 0 := by
  generalize he : List.finRange s.length = axes
  have hg (xs : List (Fin s.length)) :
      (xs.foldr (fun a (acc : Expr V .int) => indexEq (getAxis a) (.integer (c a).val) * acc) 1).eval env =
        (xs.map fun a => if d a = c a then (1 : Int) else 0).prod := by
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      change (indexEq (getAxis a) (.integer (c a).val) : Expr V .int).eval env * _ = _
      rw [ih]
      simp [indexEq, Expr.fromInteger, subExpr_eval, Expr.eval, h, sub_eq_zero, Fin.val_inj]
  unfold axisEncode
  rw [hg]
  by_cases hd : d = c
  · subst d
    simp
  · rw [ite_eq_right hd]
    obtain ⟨axis, haxis⟩ : ∃ a : Fin s.length, d a ≠ c a := by
      by_contra! hAll
      exact hd (funext hAll)
    apply List.prod_eq_zero
    apply List.mem_map.mpr
    exact ⟨axis, by simp, by simp [haxis]⟩

private def axisTable {s : Shape} {V : Kind → Type}
    (getAxis : Fin s.length → Expr V .int) (f : Coord s → Int) : Expr V .int :=
  (IntegerTable.ofFn (f ∘ (Coordinates.index s).symm)).lookup (Coordinates.offsetExpr getAxis)

private theorem axisTable_eval {s : Shape} {V : Kind → Type}
    (getAxis : Fin s.length → Expr V .int) (f : Coord s → Int) (d : Coord s)
    (env : ∀ {k}, V k → Scalar k) (h : ∀ a, (getAxis a).eval env = (d a).val) :
    (axisTable getAxis f).eval env = f d := by
  unfold axisTable
  simpa only [Function.comp_apply, Equiv.symm_apply_apply] using
    IntegerTable.eval_lookup_ofFn (f ∘ (Coordinates.index s).symm) (Coordinates.offsetExpr getAxis)
      env (Coordinates.index s d) (Coordinates.offsetExpr_eval getAxis env d h)

private abbrev IntTensor (s : Shape) : TensorTy := ⟨.int, s⟩
private abbrev RealTensor (s : Shape) : TensorTy := ⟨.real, s⟩
private abbrev ComplexTensor (s : Shape) : TensorTy := ⟨.complex, s⟩

private def envAt {s : Shape} {ts : List TensorTy} (o : Coord s) (positions : Tuple Position ts)
    (inputs : Tuple Tensor ts) : ∀ {k}, Variable s ts k → Scalar k
  | _, .outputAxis a => (o a).val
  | _, .inputAxis i a => ((positions.get i) a).val
  | _, .entry i => (inputs.get i) (positions.get i)

private theorem axisTable_eval_envAt {s : Shape} {ts : List TensorTy} (f : Coord s → Int)
    (o : Coord s) (positions : Tuple Position ts) (inputs : Tuple Tensor ts) :
    (axisTable (fun a => .var (.outputAxis a)) f).eval (envAt o positions inputs) = f o :=
  axisTable_eval _ _ _ _ (fun _ => rfl)

private def gatherBody {n : Nat} {s : Shape} (route : Coord s → Fin n) :
    Expr (Variable s [IntTensor [n]]) .int :=
  .mul (.var (.entry .here)) (indexEq (.var (.inputAxis .here 0))
    (axisTable (fun a => .var (.outputAxis a)) (fun c => (route c).val)))

/-- Gather arbitrary typed positions from a common integer source. -/
def gather {Γ : List TensorTy} {n : Nat} {s : Shape}
    (src : Slot Γ (IntTensor [n])) (route : Coord s → Fin n) : Step Γ (IntTensor s) :=
  .sum (out := IntTensor s) (.cons src .nil) (gatherBody route)

private theorem sumVector {n : Nat} (f : Coord [n] → Int) :
    ∑ i, f i = ∑ i : Fin n, f (vectorCoord i) := by
  let e : Fin n ≃ Coord [n] :=
    ⟨vectorCoord, (· 0), fun _ => rfl, fun c => by
      funext a
      exact Fin.cases rfl (fun b => b.elim0) a⟩
  exact (e.sum_comp f).symm

@[simp] theorem gather_eval {Γ : List TensorTy} {n : Nat} {s : Shape}
    (src : Slot Γ (IntTensor [n])) (route : Coord s → Fin n) (env : Tuple Tensor Γ)
    (o : Coord s) : (gather src route).eval env o = env.get src (vectorCoord (route o)) := by
  change (∑ i : Coord [n], (gatherBody route).eval
    (envAt o (.cons i .nil) (.cons (env.get src) .nil))) = _
  simp only [gatherBody, indexEq, Expr.fromInteger, subExpr_eval, Expr.eval, axisTable_eval_envAt]
  rw [sumVector]
  change (∑ i : Fin n, env.get src (vectorCoord i) *
    (if (i.val : Int) - (route o).val = 0 then 1 else 0)) = _
  simp [sub_eq_zero, Fin.val_inj, mul_ite]

private def aligned {s : Shape} {ts : List TensorTy} {t : TensorTy} (ht : t.shape = s)
    (r : Slot ts t) : Expr (Variable s ts) .int :=
  (List.finRange s.length).foldr (fun a acc => indexEq (.var (.outputAxis a))
    (.var (.inputAxis r (ht.symm ▸ a))) * acc) 1

private theorem aligned_eval {s : Shape} {ts : List TensorTy} {t : TensorTy} (ht : t.shape = s)
    (r : Slot ts t) (o i : Coord s) (env : ∀ {k}, Variable s ts k → Scalar k)
    (ho : ∀ a, env (.outputAxis a) = (o a).val)
    (hi : ∀ a : Fin s.length, env (.inputAxis r (ht.symm ▸ a)) = (i a).val) :
    (aligned ht r).eval env = if i = o then 1 else 0 := by
  have h (xs : List (Fin s.length)) :
      (xs.foldr (fun a (acc : Expr (Variable s ts) .int) => indexEq (.var (.outputAxis a))
        (.var (.inputAxis r (ht.symm ▸ a))) * acc) 1).eval env =
      (xs.map fun a => if o a = i a then (1 : Int) else 0).prod := by
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      change (indexEq (.var (.outputAxis a)) (.var (.inputAxis r (ht.symm ▸ a))) :
          Expr (Variable s ts) .int).eval env * _ = _
      rw [ih]
      simp [indexEq, Expr.fromInteger, subExpr_eval, Expr.eval, ho, hi, sub_eq_zero, Fin.val_inj]
  unfold aligned
  rw [h]
  by_cases hh : i = o
  · subst i
    simp
  · rw [ite_eq_right hh]
    obtain ⟨a, ha⟩ : ∃ a : Fin s.length, o a ≠ i a := by
      by_contra! hAll
      exact hh (funext hAll).symm
    exact List.prod_eq_zero (List.mem_map.mpr ⟨a, by simp, by simp [ha]⟩)

private def ratiosBody (s : Shape) : Expr (Variable s [IntTensor s, IntTensor s]) .real :=
  .mul (.mul (.div (.toReal (.var (.entry .here))) (.toReal (.var (.entry (.next .here)))))
    (.toReal (aligned rfl .here))) (.toReal (aligned rfl (.next .here)))

private theorem aligned_eval_envAt {s : Shape} {ts : List TensorTy} {k : Kind}
    (r : Slot ts ⟨k, s⟩) (o : Coord s) (positions : Tuple Position ts) (inputs : Tuple Tensor ts) :
    (aligned rfl r).eval (envAt o positions inputs) = if positions.get r = o then 1 else 0 :=
  aligned_eval rfl r o (positions.get r) _ (fun _ => rfl) (fun _ => rfl)

private def ratios {Γ : List TensorTy} {s : Shape}
    (num den : Slot Γ (IntTensor s)) : Step Γ (RealTensor s) :=
  .sum (out := RealTensor s) (.cons num (.cons den .nil)) (ratiosBody s)

@[simp] private theorem ratios_eval {Γ : List TensorTy} {s : Shape}
    (num den : Slot Γ (IntTensor s)) (env : Tuple Tensor Γ) (o : Coord s) :
    (ratios num den).eval env o = (env.get num o : Real) / (env.get den o : Real) := by
  change (∑ i : Coord s, ∑ j : Coord s, (ratiosBody s).eval
    (envAt o (.cons i (.cons j .nil)) (.cons (env.get num) (.cons (env.get den) .nil)))) = _
  simp [ratiosBody, Expr.eval, aligned_eval_envAt, envAt, Tuple.get, mul_ite]

/-- Decode selected rational fields as a shaped real tensor. -/
def projectFields {l : Layout} {s : Shape} (fields : Coord s → Field l) :
    TensorMap [Master l] [RealTensor s] :=
  .bind (gather .here (fun c => masterIndex (fields c) 0)) <|
    .bind (gather (.next .here) (fun c => masterIndex (fields c) 1)) <|
      .bind (ratios (.next .here) .here) <| .ret (.cons .here .nil)

@[simp] theorem projectFields_eval {l : Layout} {s : Shape} (fields : Coord s → Field l)
    (w : Tensor (Master l)) :
    (projectFields fields).eval (.cons w .nil) = .cons (fun c => read w (fields c)) .nil := by
  simp only [projectFields, TensorMap.eval, selectTensors, Tuple.get]
  congr 1
  funext c
  simp [Tuple.get, read, readInt]

inductive IntForm (l : Layout) where
  | field (f : Field l) (part : Fin 2)
  | literal (z : Int)
  | scaled (z : Int) (f : Field l) (part : Fin 2)

def IntForm.eval {l : Layout} (w : Tensor (Master l)) : IntForm l → Int
  | .field f part => readInt w f part
  | .literal z => z
  | .scaled z f part => z * readInt w f part

private def IntForm.key {l : Layout} : IntForm l → Int
  | .field f part | .scaled _ f part => (masterIndex f part).val
  | .literal _ => -1

private def IntForm.factor {l : Layout} : IntForm l → Int
  | .field .. => 1
  | .literal _ => 0
  | .scaled z .. => z

private def IntForm.literalPart {l : Layout} : IntForm l → Int
  | .literal z => z
  | _ => 0

private def formBody {l : Layout} {s : Shape} (forms : Coord s → IntForm l) :
    Expr (Variable s [Master l]) .int :=
  let axis := fun a => Expr.var (.outputAxis a)
  .mul (.mul (axisTable axis (IntForm.factor ∘ forms)) (.var (.entry .here)))
    (indexEq (.var (.inputAxis .here 0)) (axisTable axis (IntForm.key ∘ forms)))

private def literalPartStep {l : Layout} {Γ : List TensorTy} {s : Shape}
    (src : Slot Γ (IntTensor s)) (forms : Coord s → IntForm l) : Step Γ (IntTensor s) :=
  .sum (out := IntTensor s) (.cons src .nil)
    (.mul (.add (.var (.entry .here)) (axisTable (fun a => .var (.outputAxis a))
      (IntForm.literalPart ∘ forms))) (aligned rfl .here))

def projectInt {l : Layout} {s : Shape} (forms : Coord s → IntForm l) :
    TensorMap [Master l] [IntTensor s] :=
  .bind (.sum (out := IntTensor s) (.cons .here .nil) (formBody forms))
    (.bind (literalPartStep .here forms) (.ret (.cons .here .nil)))

private theorem literalPartStep_eval {l : Layout} {Γ : List TensorTy} {s : Shape}
    (src : Slot Γ (IntTensor s)) (forms : Coord s → IntForm l) (env : Tuple Tensor Γ) (o : Coord s) :
    (literalPartStep src forms).eval env o = env.get src o + (forms o).literalPart := by
  change (∑ i : Coord s, (Expr.mul (.add (.var (.entry .here)) (axisTable (fun a => .var (.outputAxis a))
    (IntForm.literalPart ∘ forms))) (aligned rfl .here) : Expr (Variable s [IntTensor s]) .int).eval
    (envAt o (.cons i .nil) (.cons (env.get src) .nil))) = _
  simp [Expr.eval, aligned_eval_envAt, axisTable_eval_envAt, envAt, Tuple.get, mul_ite]

@[simp] theorem projectInt_eval {l : Layout} {s : Shape} (forms : Coord s → IntForm l)
    (w : Tensor (Master l)) :
    (projectInt forms).eval (.cons w .nil) = .cons (fun c => IntForm.eval w (forms c)) .nil := by
  simp only [projectInt, TensorMap.eval, selectTensors, Tuple.get]
  congr 1
  funext o
  rw [literalPartStep_eval]
  change (∑ i : Coord [_], (formBody forms).eval (envAt o (.cons i .nil) (.cons w .nil))) + _ = _
  simp only [formBody, Expr.eval, indexEq, Expr.fromInteger, subExpr_eval, axisTable_eval_envAt]
  rw [sumVector]
  change (∑ i : Fin (l.slots * 2), (forms o).factor * w (vectorCoord i) *
    (if (i.val : Int) - (forms o).key = 0 then 1 else 0)) + _ = _
  cases forms o <;> simp [IntForm.factor, IntForm.key, IntForm.literalPart,
    IntForm.eval, readInt, sub_eq_zero, Fin.val_inj, mul_ite]

inductive RatForm (l : Layout) where
  | field (f : Field l)
  | literal (r : Rat)
  | scaled (r : Rat) (f : Field l)

noncomputable def RatForm.eval {l : Layout} (w : Tensor (Master l)) : RatForm l → Real
  | .field f => read w f
  | .literal r => r
  | .scaled r f => (r : Real) * read w f

private def RatForm.num {l : Layout} : RatForm l → IntForm l
  | .field f => .field f 0
  | .literal r => .literal r.num
  | .scaled r f => .scaled r.num f 0

private def RatForm.den {l : Layout} : RatForm l → IntForm l
  | .field f => .field f 1
  | .literal r => .literal r.den
  | .scaled r f => .scaled r.den f 1

private theorem RatForm.eval_quotient {l : Layout} (w : Tensor (Master l)) (r : RatForm l) :
    (r.num.eval w : Real) / (r.den.eval w : Real) = r.eval w := by
  cases r with
  | field f => rfl
  | literal r => simp [RatForm.num, RatForm.den, IntForm.eval, RatForm.eval, Rat.cast_def]
  | scaled r f =>
    simp [RatForm.num, RatForm.den, IntForm.eval, RatForm.eval, Rat.cast_def, read, Int.cast_mul,
      mul_div_mul_comm]

def projectReal {l : Layout} {s : Shape} (forms : Coord s → RatForm l) :
    TensorMap [Master l] [RealTensor s] :=
  pipeMaps (pairMaps (projectInt (RatForm.num ∘ forms)) (projectInt (RatForm.den ∘ forms)))
    (.bind (ratios .here (.next .here)) (.ret (.cons .here .nil)))

@[simp] theorem projectReal_eval {l : Layout} {s : Shape} (forms : Coord s → RatForm l)
    (w : Tensor (Master l)) :
    (projectReal forms).eval (.cons w .nil) = .cons (fun c => RatForm.eval w (forms c)) .nil := by
  simp only [projectReal, TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval, projectInt_eval, Tuple.append, TensorMap.eval,
    selectTensors, Tuple.get]
  congr 1
  funext o
  simpa only [ratios_eval, Tuple.get, Function.comp_apply] using RatForm.eval_quotient w (forms o)

private def pairBody (s : Shape) : Expr (Variable s [RealTensor s, RealTensor s]) .complex :=
  .mul (.mul (.pair (.var (.entry .here)) (.var (.entry (.next .here))))
    (.toComplex (.toReal (aligned rfl .here))))
    (.toComplex (.toReal (aligned rfl (.next .here))))

private def pairShaped {Γ : List TensorTy} {s : Shape} (a b : Slot Γ (RealTensor s)) :
    Step Γ (ComplexTensor s) :=
  .sum (out := ComplexTensor s) (.cons a (.cons b .nil)) (pairBody s)

private theorem pairShaped_eval {Γ : List TensorTy} {s : Shape} (a b : Slot Γ (RealTensor s))
    (env : Tuple Tensor Γ) (o : Coord s) :
    (pairShaped a b).eval env o = ⟨env.get a o, env.get b o⟩ := by
  change (∑ i : Coord s, ∑ j : Coord s, (pairBody s).eval
    (envAt o (.cons i (.cons j .nil)) (.cons (env.get a) (.cons (env.get b) .nil)))) = _
  simp [pairBody, Expr.eval, aligned_eval_envAt, envAt, Tuple.get, apply_ite]

def projectComplex {l : Layout} {s : Shape} (re im : Coord s → RatForm l) :
    TensorMap [Master l] [ComplexTensor s] :=
  pipeMaps (pairMaps (projectReal re) (projectReal im))
    (.bind (pairShaped .here (.next .here)) (.ret (.cons .here .nil)))

@[simp] theorem projectComplex_eval {l : Layout} {s : Shape} (re im : Coord s → RatForm l)
    (w : Tensor (Master l)) :
    (projectComplex re im).eval (.cons w .nil) =
      .cons (fun c => Complex.mk (RatForm.eval w (re c)) (RatForm.eval w (im c))) .nil := by
  simp only [projectComplex, TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval, projectReal_eval, Tuple.append, TensorMap.eval,
    selectTensors, Tuple.get]
  congr 1
  funext o
  simp [pairShaped_eval, Tuple.get]

end NonUniqueEuler.Verify.Contract
