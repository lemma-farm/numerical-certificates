import bridge.Layout
import NumericalCertificates.Auxiliary.IntegerTable
import NumericalCertificates.Auxiliary.Time

/-! A symbolic time axis addresses the Taylor bank of the common integer tensor. -/

namespace NonUniqueEuler.Verify.Contract

open NumericalCertificates.Auxiliary

open NumericalCertificates TensorMap
open private sumExpr sumExpr_eval axisEncode axisEncode_eval envAt sumVector
  aligned aligned_eval_envAt ratios ratios_eval pairShaped pairShaped_eval
  subExpr_eval IntForm.key IntForm.factor IntForm.literalPart RatForm.num RatForm.den RatForm.eval_quotient
  from bridge.Layout

private abbrev BankField (l : Layout) := Fin 20 ⊕ (Fin 2 × Fin 4 × Fin (l.order + 2) × Face)

private def stepField {l : Layout} (q : Fin l.queries) (t : Fin l.steps) (f : BankField l) :
    Field l := .inr (.inr (q, t, f))

private def stride (l : Layout) : Nat := 2 * (20 + 2 * (4 * ((l.order + 2) * 4)))

private theorem step_affine {l : Layout} (q : Fin l.queries) (i j : Fin l.steps)
    (f : BankField l) (part : Fin 2) :
    (masterIndex (stepField q i f) part).val + stride l * j.val =
      (masterIndex (stepField q j f) part).val + stride l * i.val := by
  let jets : (Fin 4 × Fin (l.order + 2) × Face) ≃ Fin (4 * ((l.order + 2) * 4)) :=
    (Equiv.prodCongr (Equiv.refl (Fin 4)) finProdFinEquiv).trans finProdFinEquiv
  let both := (Equiv.prodCongr (Equiv.refl (Fin 2)) jets).trans finProdFinEquiv
  let fields := (Equiv.sumCongr (Equiv.refl (Fin 20)) both).trans finSumFinEquiv
  let B := 20 + 2 * (4 * ((l.order + 2) * 4))
  change part.val + 2 * ((l.cells * 6 + l.vertices) +
    (l.queries * 17 + (((fields f : Fin B).val + B * i.val) + (l.steps * B) * q.val))) +
      (2 * B) * j.val = part.val + 2 * ((l.cells * 6 + l.vertices) +
    (l.queries * 17 + (((fields f : Fin B).val + B * j.val) + (l.steps * B) * q.val))) +
      (2 * B) * i.val
  ring

/-- A fixed slot, a slot in each time row, or the state immediately preceding that row. -/
inductive TimeField (l : Layout) (q : Fin l.queries) where
  | fixed (field : Field l)
  | moving (field : BankField l)
  | predecessor (face : StateFace)

namespace TimeField

private def successorField {l : Layout} (f : StateFace) : BankField l := .inl (f.castAdd 12)

def successor {l : Layout} {q : Fin l.queries} (f : StateFace) : TimeField l q :=
  .moving (successorField f)

def prior {l : Layout} {q : Fin l.queries} (f : StateFace) : TimeField l q :=
  .moving (.inl ((f.natAdd 8).castAdd 4))

def gronwall {l : Layout} {q : Fin l.queries} (f : Fin 4) : TimeField l q :=
  .moving (.inl (f.natAdd 16))

def jet {l : Layout} {q : Fin l.queries} (e : Expansion) (j : Jet)
    (k : Fin (l.order + 2)) (f : Face) : TimeField l q :=
  .moving (.inr (e.index, j.index, k, f))

def solution {l : Layout} {q : Fin l.queries} (e : Expansion)
    (k : Fin (l.order + 2)) (f : Face) : TimeField l q :=
  let state := match e with | .point => predecessor | .whole => prior
  if k.val = 0 then state (valueFace f)
  else if k.val = 1 then state (slopeFace f)
  else jet e .solution k f

def atTime {l : Layout} {q : Fin l.queries} (t : Fin l.steps) : TimeField l q → Field l
  | .fixed f => f
  | .moving j => stepField q t j
  | .predecessor f => Field.predecessor q t f

@[simp] theorem successor_atTime {l : Layout} {q : Fin l.queries} (t : Fin l.steps) (f : StateFace) :
    (successor (q := q) f).atTime t = Field.successor q t f := rfl

@[simp] theorem prior_atTime {l : Layout} {q : Fin l.queries} (t : Fin l.steps) (f : StateFace) :
    (prior (q := q) f).atTime t = Field.prior q t f := rfl

@[simp] theorem gronwall_atTime {l : Layout} {q : Fin l.queries} (t : Fin l.steps) (f : Fin 4) :
    (gronwall (q := q) f).atTime t = Field.gronwall q t f := rfl

@[simp] theorem jet_atTime {l : Layout} {q : Fin l.queries} (t : Fin l.steps) (e : Expansion)
    (j : Jet) (k : Fin (l.order + 2)) (f : Face) :
    (jet (q := q) e j k f).atTime t = Field.jet q t e j k f := rfl

@[simp] theorem solution_atTime {l : Layout} {q : Fin l.queries} (t : Fin l.steps) (e : Expansion)
    (k : Fin (l.order + 2)) (f : Face) :
    (solution (q := q) e k f).atTime t = Field.solution q t e k f := by
  unfold solution Field.solution
  cases e <;> split_ifs <;> rfl

private def movingIndex {l : Layout} {V : Kind → Type} (q : Fin l.queries)
    (f : BankField l) (part : Fin 2) (t : Expr V .int) : Expr V .int :=
  if h : 0 < l.steps then
    .add (.integer (masterIndex (stepField q ⟨0,h⟩ f) part).val) (.mul (.integer (stride l)) t)
  else 0

private theorem movingIndex_eval {l : Layout} {V : Kind → Type} (q : Fin l.queries)
    (f : BankField l) (part : Fin 2) (t : Expr V .int) (env : ∀ {k}, V k → Scalar k)
    (i : Fin l.steps) (ht : t.eval env = (i.val : Int)) :
    (movingIndex q f part t).eval env = (masterIndex (stepField q i f) part).val := by
  have h : 0 < l.steps := Nat.zero_lt_of_lt i.isLt
  have ha := step_affine q i ⟨0,h⟩ f part
  simp only [mul_zero, Nat.add_zero] at ha
  simp only [movingIndex, dite_eq_left h, Expr.eval, ht]
  have haCast := congrArg (fun x : Nat => (x : Int)) ha.symm
  push_cast at haCast
  exact haCast

private def index {l : Layout} {q : Fin l.queries} {V : Kind → Type} (f : TimeField l q)
    (part : Fin 2) (t : Expr V .int) : Expr V .int :=
  match f with
  | .fixed f => .integer (masterIndex f part).val
  | .moving f => movingIndex q f part t
  | .predecessor f =>
    let first := Expr.delta t
    .add (.mul first (.integer (masterIndex (Field.initial q f) part).val))
      (.mul (.sub 1 first) (movingIndex q (successorField f) part (.sub t 1)))

private theorem index_eval {l : Layout} {q : Fin l.queries} {V : Kind → Type}
    (f : TimeField l q) (part : Fin 2) (t : Expr V .int) (env : ∀ {k}, V k → Scalar k)
    (i : Fin l.steps) (ht : t.eval env = (i.val : Int)) :
    (index f part t).eval env = (masterIndex (f.atTime i) part).val := by
  cases f with
  | fixed f => rfl
  | moving f => exact movingIndex_eval q f part t env i ht
  | predecessor f =>
    by_cases h : i.val = 0
    · simp [index, Expr.eval, ht, h, atTime, Field.predecessor]
    · let j : Fin l.steps := ⟨i.val - 1, by omega⟩
      have hj : (Expr.sub t (1 : Expr V .int)).eval env = (j.val : Int) := by
        change t.eval env - 1 = _
        rw [ht]
        change (i.val : Int) - 1 = ((i.val - 1 : Nat) : Int)
        rw [Int.ofNat_sub (by omega : 1 ≤ i.val)]
        rfl
      simp [index, Expr.eval, ht, h, atTime, Field.predecessor, movingIndex_eval q _ _ _ env j hj,
        stepField, successorField, Field.successor, j]; rfl

end TimeField

inductive TimeIntForm (l : Layout) (q : Fin l.queries) where
  | field (f : TimeField l q) (part : Fin 2)
  | literal (z : Int)
  | scaled (z : Int) (f : TimeField l q) (part : Fin 2)
  | varyingLiteral (z : Fin l.steps → Int)
  | varyingScale (z : Fin l.steps → Int) (f : TimeField l q) (part : Fin 2)

namespace TimeIntForm

def atTime {l : Layout} {q : Fin l.queries} (i : Fin l.steps) : TimeIntForm l q → IntForm l
  | .field f p => .field (f.atTime i) p
  | .literal z => .literal z
  | .scaled z f p => .scaled z (f.atTime i) p
  | .varyingLiteral z => .literal (z i)
  | .varyingScale z f p => .scaled (z i) (f.atTime i) p

def eval {l : Layout} {q : Fin l.queries} (w : Tensor (Master l)) (i : Fin l.steps)
    (f : TimeIntForm l q) : Int := IntForm.eval w (f.atTime i)

private def key {l : Layout} {q : Fin l.queries} {V : Kind → Type}
    (t : Expr V .int) : TimeIntForm l q → Expr V .int
  | .field f p | .scaled _ f p | .varyingScale _ f p => f.index p t
  | .literal _ | .varyingLiteral _ => .integer (-1)

private def factor {l : Layout} {q : Fin l.queries} {V : Kind → Type}
    (t : Expr V .int) : TimeIntForm l q → Expr V .int
  | .field .. => 1
  | .literal _ | .varyingLiteral _ => 0
  | .scaled z .. => .integer z
  | .varyingScale z .. => (IntegerTable.ofFn z).lookup t

private def literalPart {l : Layout} {q : Fin l.queries} {V : Kind → Type}
    (t : Expr V .int) : TimeIntForm l q → Expr V .int
  | .literal z => .integer z
  | .varyingLiteral z => (IntegerTable.ofFn z).lookup t
  | _ => 0

private theorem key_eval {l : Layout} {q : Fin l.queries} {V : Kind → Type}
    (t : Expr V .int) (f : TimeIntForm l q) (env : ∀ {k}, V k → Scalar k)
    (i : Fin l.steps) (ht : t.eval env = (i.val : Int)) :
    (key t f).eval env = (IntForm.key (f.atTime i)) := by
  cases f <;> simp [key, atTime, IntForm.key, Expr.eval, TimeField.index_eval _ _ t env i ht]

private theorem factor_eval {l : Layout} {q : Fin l.queries} {V : Kind → Type}
    (t : Expr V .int) (f : TimeIntForm l q) (env : ∀ {k}, V k → Scalar k)
    (i : Fin l.steps) (ht : t.eval env = (i.val : Int)) :
    (factor t f).eval env = (IntForm.factor (f.atTime i)) := by
  cases f <;> simp [factor, atTime, IntForm.factor, Expr.eval,
    IntegerTable.eval_lookup_ofFn _ t env i ht]

private theorem literalPart_eval {l : Layout} {q : Fin l.queries} {V : Kind → Type}
    (t : Expr V .int) (f : TimeIntForm l q) (env : ∀ {k}, V k → Scalar k)
    (i : Fin l.steps) (ht : t.eval env = (i.val : Int)) :
    (literalPart t f).eval env = (IntForm.literalPart (f.atTime i)) := by
  cases f <;> simp [literalPart, atTime, IntForm.literalPart, Expr.eval,
    IntegerTable.eval_lookup_ofFn _ t env i ht]

end TimeIntForm

/-- Choose among local positions only. The leading time axis never appears in this sum. -/
private noncomputable def localChoice {n : Nat} {s : Shape} {ts : List TensorTy}
    (form : Coord s → Expr (Variable (n :: s) ts) .int) : Expr (Variable (n :: s) ts) .int :=
  sumExpr (Finset.univ : Finset (Coord s)).toList fun o =>
    .mul (axisEncode (fun a => .var (.outputAxis a.succ)) o) (form o)

private theorem localMask_eval {n : Nat} {s : Shape} {ts : List TensorTy}
    (c o : Coord s) (t : Fin n) (positions : Tuple Position ts) (inputs : Tuple Tensor ts) :
    (axisEncode (fun a => .var (.outputAxis a.succ)) c).eval
      (envAt (timeCoord t o) positions inputs) = if o = c then 1 else 0 :=
  axisEncode_eval _ _ _ _ (fun _ => rfl)

private theorem localChoice_eval {n : Nat} {s : Shape} {ts : List TensorTy}
    (form : Coord s → Expr (Variable (n :: s) ts) .int) (t : Fin n) (o : Coord s)
    (positions : Tuple Position ts) (inputs : Tuple Tensor ts) :
    (localChoice form).eval (envAt (timeCoord t o) positions inputs) =
      (form o).eval (envAt (timeCoord t o) positions inputs) := by
  rw [localChoice, sumExpr_eval, Finset.sum_map_toList]
  simp [Expr.eval, localMask_eval, ite_mul]

private def timeAxis {n : Nat} {s : Shape} {ts : List TensorTy} : Expr (Variable (n :: s) ts) .int :=
  .var (.outputAxis ⟨0, Nat.zero_lt_succ _⟩)

private theorem factorAt {l : Layout} {q : Fin l.queries} {s : Shape} {ts : List TensorTy}
    (f : TimeIntForm l q) (t : Fin l.steps) (o : Coord s)
    (positions : Tuple Position ts) (inputs : Tuple Tensor ts) :
    (TimeIntForm.factor timeAxis f).eval (envAt (timeCoord t o) positions inputs) =
      IntForm.factor (f.atTime t) :=
  TimeIntForm.factor_eval _ _ _ _ rfl

private theorem keyAt {l : Layout} {q : Fin l.queries} {s : Shape} {ts : List TensorTy}
    (f : TimeIntForm l q) (t : Fin l.steps) (o : Coord s)
    (positions : Tuple Position ts) (inputs : Tuple Tensor ts) :
    (TimeIntForm.key timeAxis f).eval (envAt (timeCoord t o) positions inputs) =
      IntForm.key (f.atTime t) :=
  TimeIntForm.key_eval _ _ _ _ rfl

private theorem literalAt {l : Layout} {q : Fin l.queries} {s : Shape} {ts : List TensorTy}
    (f : TimeIntForm l q) (t : Fin l.steps) (o : Coord s)
    (positions : Tuple Position ts) (inputs : Tuple Tensor ts) :
    (TimeIntForm.literalPart timeAxis f).eval (envAt (timeCoord t o) positions inputs) =
      IntForm.literalPart (f.atTime t) :=
  TimeIntForm.literalPart_eval _ _ _ _ rfl

private noncomputable def timeBody {l : Layout} {q : Fin l.queries} {s : Shape}
    (forms : Coord s → TimeIntForm l q) : Expr (Variable (l.steps :: s) [Master l]) .int :=
  .mul (.mul (localChoice (fun o => (forms o).factor timeAxis)) (.var (.entry .here)))
    (indexEq (.var (.inputAxis .here 0)) (localChoice (fun o => (forms o).key timeAxis)))

private noncomputable def timeLiteralBody {l : Layout} {q : Fin l.queries} {s : Shape}
    (forms : Coord s → TimeIntForm l q) :
    Expr (Variable (l.steps :: s) [⟨.int,l.steps :: s⟩]) .int :=
  .mul (.add (.var (.entry .here)) (localChoice (fun o => (forms o).literalPart timeAxis)))
    (aligned rfl .here)

noncomputable def projectTimeInt {l : Layout} {q : Fin l.queries} {s : Shape}
    (forms : Coord s → TimeIntForm l q) : TensorMap [Master l] [TimeTy l.steps ⟨.int,s⟩] :=
  .bind (.sum (out := ⟨.int,l.steps :: s⟩) (.cons .here .nil) (timeBody forms))
    (.bind (.sum (out := ⟨.int,l.steps :: s⟩) (.cons .here .nil) (timeLiteralBody forms))
      (.ret (.cons .here .nil)))

private theorem timeLiteral_eval {l : Layout} {q : Fin l.queries} {s : Shape}
    (forms : Coord s → TimeIntForm l q) (a : Tensor ⟨.int,l.steps :: s⟩)
    (t : Fin l.steps) (o : Coord s) :
    (∑ r : Coord (l.steps :: s), (timeLiteralBody forms).eval
      (envAt (timeCoord t o) (.cons r .nil) (.cons a .nil))) =
      a (timeCoord t o) + (IntForm.literalPart ((forms o).atTime t)) := by
  simp only [timeLiteralBody, Expr.eval, aligned_eval_envAt, localChoice_eval]
  simp [envAt, Tuple.get, literalAt, mul_ite]

@[simp] theorem projectTimeInt_eval {l : Layout} {q : Fin l.queries} {s : Shape}
    (forms : Coord s → TimeIntForm l q) (w : Tensor (Master l)) (t : Fin l.steps) (o : Coord s) :
    ((projectTimeInt forms).eval (.cons w .nil)).get .here (timeCoord t o) =
      TimeIntForm.eval w t (forms o) := by
  change (∑ r : Coord (l.steps :: s), (timeLiteralBody forms).eval
    (envAt (timeCoord t o) (.cons r .nil) (.cons (fun u => ∑ j : Coord [l.slots * 2],
      (timeBody forms).eval (envAt u (.cons j .nil) (.cons w .nil))) .nil))) = _
  rw [timeLiteral_eval]
  simp only [timeBody, indexEq, Expr.fromInteger, subExpr_eval, Expr.eval, localChoice_eval]
  simp only [factorAt, keyAt]
  rw [sumVector]
  change (∑ j : Fin (l.slots * 2), (IntForm.factor ((forms o).atTime t)) * w (vectorCoord j) *
    (if (j.val : Int) - (IntForm.key ((forms o).atTime t)) = 0 then 1 else 0)) + _ = _
  unfold TimeIntForm.eval
  cases (forms o).atTime t <;> simp [IntForm.factor, IntForm.key, IntForm.literalPart,
    IntForm.eval, readInt, sub_eq_zero, Fin.val_inj, mul_ite]

inductive TimeRatForm (l : Layout) (q : Fin l.queries) where
  | field (f : TimeField l q)
  | literal (r : Rat)
  | scaled (r : Rat) (f : TimeField l q)
  | varyingLiteral (r : Fin l.steps → Rat)
  | varyingScale (r : Fin l.steps → Rat) (f : TimeField l q)

namespace TimeRatForm

def atTime {l : Layout} {q : Fin l.queries} (i : Fin l.steps) : TimeRatForm l q → RatForm l
  | .field f => .field (f.atTime i)
  | .literal r => .literal r
  | .scaled r f => .scaled r (f.atTime i)
  | .varyingLiteral r => .literal (r i)
  | .varyingScale r f => .scaled (r i) (f.atTime i)

noncomputable def eval {l : Layout} {q : Fin l.queries} (w : Tensor (Master l))
    (i : Fin l.steps) (f : TimeRatForm l q) : Real := RatForm.eval w (f.atTime i)

private def num {l : Layout} {q : Fin l.queries} : TimeRatForm l q → TimeIntForm l q
  | .field f => .field f 0
  | .literal r => .literal r.num
  | .scaled r f => .scaled r.num f 0
  | .varyingLiteral r => .varyingLiteral (fun t => (r t).num)
  | .varyingScale r f => .varyingScale (fun t => (r t).num) f 0

private def den {l : Layout} {q : Fin l.queries} : TimeRatForm l q → TimeIntForm l q
  | .field f => .field f 1
  | .literal r => .literal r.den
  | .scaled r f => .scaled r.den f 1
  | .varyingLiteral r => .varyingLiteral (fun t => ((r t).den : Int))
  | .varyingScale r f => .varyingScale (fun t => ((r t).den : Int)) f 1

private theorem eval_quotient {l : Layout} {q : Fin l.queries} (w : Tensor (Master l))
    (t : Fin l.steps) (f : TimeRatForm l q) :
    (f.num.eval w t : Real) / (f.den.eval w t : Real) = f.eval w t := by
  have hn : f.num.atTime t = RatForm.num (f.atTime t) := by cases f <;> rfl
  have hd : f.den.atTime t = RatForm.den (f.atTime t) := by cases f <;> rfl
  unfold TimeIntForm.eval TimeRatForm.eval
  exact hn.symm ▸ hd.symm ▸ RatForm.eval_quotient w (f.atTime t)

end TimeRatForm

private theorem tuple_singleton {p : TensorTy} (u : Tuple Tensor [p]) :
    u = .cons (u.get .here) .nil := by
  cases u with
  | cons _ rest => cases rest; rfl

noncomputable def projectTimeReal {l : Layout} {q : Fin l.queries} {s : Shape}
    (forms : Coord s → TimeRatForm l q) : TensorMap [Master l] [TimeTy l.steps ⟨.real,s⟩] :=
  pipeMaps (pairMaps (projectTimeInt (TimeRatForm.num ∘ forms)) (projectTimeInt (TimeRatForm.den ∘ forms)))
    (.bind (ratios .here (.next .here)) (.ret (.cons .here .nil)))

@[simp] theorem projectTimeReal_eval {l : Layout} {q : Fin l.queries} {s : Shape}
    (forms : Coord s → TimeRatForm l q) (w : Tensor (Master l)) (t : Fin l.steps) (o : Coord s) :
    ((projectTimeReal forms).eval (.cons w .nil)).get .here (timeCoord t o) =
      TimeRatForm.eval w t (forms o) := by
  rw [projectTimeReal, TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval]
  rw [tuple_singleton ((projectTimeInt (TimeRatForm.num ∘ forms)).eval _),
    tuple_singleton ((projectTimeInt (TimeRatForm.den ∘ forms)).eval _)]
  simpa only [Tuple.append, TensorMap.eval, selectTensors, Tuple.get, ratios_eval,
    projectTimeInt_eval, Function.comp_apply] using TimeRatForm.eval_quotient w t (forms o)

noncomputable def projectTimeComplex {l : Layout} {q : Fin l.queries} {s : Shape}
    (re im : Coord s → TimeRatForm l q) : TensorMap [Master l] [TimeTy l.steps ⟨.complex,s⟩] :=
  pipeMaps (pairMaps (projectTimeReal re) (projectTimeReal im))
    (.bind (pairShaped .here (.next .here)) (.ret (.cons .here .nil)))

@[simp] theorem projectTimeComplex_eval {l : Layout} {q : Fin l.queries} {s : Shape}
    (re im : Coord s → TimeRatForm l q) (w : Tensor (Master l)) (t : Fin l.steps) (o : Coord s) :
    ((projectTimeComplex re im).eval (.cons w .nil)).get .here (timeCoord t o) =
      ⟨TimeRatForm.eval w t (re o), TimeRatForm.eval w t (im o)⟩ := by
  rw [projectTimeComplex, TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval]
  rw [tuple_singleton ((projectTimeReal re).eval _), tuple_singleton ((projectTimeReal im).eval _)]
  simp [Tuple.append, TensorMap.eval, selectTensors, Tuple.get, pairShaped_eval]

end NonUniqueEuler.Verify.Contract
