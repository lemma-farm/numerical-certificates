import Auxiliary.EnergyLeafLowSlots
import Translation.TreeCandidateProgramTools
import Translation.AssemblyRowFunctionalNativeOwnScalar
import Batteries.Tactic.OpenPrivate

namespace AlpogeBuckmaster.Translation.AssemblyGamma.NativeTensor
open NumericalCertificates ComplexNode CellPolynomials TreeCandidate.Program
open AssemblyRows (RowComplexMap rowComplexAt rowComplexAt_eval)
open private lookup sumPositions from NumericalCertificates.Real
open private sum_cons from Auxiliary.EnergyLeafLowSlots
noncomputable section

abbrev ComplexTable (shape : Shape) : TensorTy := ⟨.complex,shape⟩

private def asComplex {V : Kind → Type} (x : Expr V .int) : Expr V .complex :=
  .toComplex (.toReal x)

private def gate {V : Kind → Type} (a b : Expr V .int) : Expr V .complex :=
  asComplex (.delta (.sub a b))

private def matching {V : Kind → Type} {d : ℕ} (a b : Fin d → Expr V .int) :
    Expr V .complex :=
  (List.ofFn fun i => gate (a i) (b i)).foldr Expr.mul (asComplex (.integer 1))

private theorem matching_eval {V : Kind → Type} (env : ∀ {k}, V k → Scalar k)
    (s : Shape) (a b : Coord s) (x y : Fin s.length → Expr V .int)
    (hx : ∀ i, (x i).eval env = (a i).val) (hy : ∀ i, (y i).eval env = (b i).val) :
    (matching x y).eval env = if a = b then 1 else 0 := by
  classical
  have evalGate (i : Fin s.length) : (gate (x i) (y i)).eval env =
      if a i = b i then 1 else 0 := by
    unfold gate asComplex
    simp only [Expr.eval, hx, hy, sub_eq_zero, Int.natCast_inj, Fin.val_inj]
    split_ifs <;> norm_num
  unfold matching
  have fold (l : List (Fin s.length)) :
      ((l.map fun i => gate (x i) (y i)).foldr Expr.mul (asComplex (.integer 1))).eval env =
        if ∀ i ∈ l, a i = b i then 1 else 0 := by
    induction l with
    | nil => simp [asComplex, Expr.eval]
    | cons i l ih =>
      simp only [List.map_cons, List.foldr_cons, Expr.eval, evalGate, ih, List.mem_cons,
        forall_eq_or_imp]
      split_ifs <;> simp_all
  have done := fold (List.finRange s.length)
  rw [List.finRange, List.map_ofFn] at done
  refine done.trans ?_
  congr 1
  simp only [List.mem_ofFn, exists_eq, forall_const, funext_iff]

/-- Read a fixed complex coordinate from a tensor of any finite shape. -/
def get (o : Coord s) : Values (ComplexTable s) C0 :=
  .bind (.sum (out := C0) (.cons .here .nil)
    (.mul (matching (fun i => .var (.inputAxis .here i)) (fun i => .integer (o i).val))
      (.var (.entry (t := ComplexTable s) .here)))) (.ret (.cons .here .nil))

theorem get_eval (a : Tensor (ComplexTable s)) (o : Coord s) :
    rowComplexAt (get o) a = a o := by
  classical
  let out : Coord [] := CellReductionCredit.scalarCoord
  change (∑ u : Coord s,
    (matching (fun i => .var (.inputAxis .here i)) (fun i => .integer (o i).val)).eval
      (lookup out (.cons u .nil) (.cons a .nil)) * a u) = a o
  have term (u : Coord s) :=
    matching_eval (fun {k} => @lookup [] [ComplexTable s] k out (.cons u .nil) (.cons a .nil))
      s u o (fun i => .var (.inputAxis .here i)) (fun i => .integer (o i).val)
      (fun _ => rfl) (fun _ => rfl)
  simp only [term, ite_mul, zero_mul, one_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

def entry (a : Values P (ComplexTable s)) (o : Coord s) : RowComplexMap P :=
  a.pipeMaps (get o)

@[simp] theorem entry_eval (a : Values P (ComplexTable s)) (o : Coord s) (w : Tensor P) :
    rowComplexAt (entry a o) w = read a w o := by
  simp only [rowComplexAt,entry,read_pipeMaps]
  exact get_eval (read a w) o

private def place (o : Coord s) : Values C0 (ComplexTable s) :=
  .bind (.sum (out := ComplexTable s) (.cons .here .nil)
    (.mul (matching (fun i => .var (.outputAxis i)) (fun i => .integer (o i).val))
      (.var (.entry (t := C0) .here)))) (.ret (.cons .here .nil))

private theorem place_eval (a : Tensor C0) (o p : Coord s) :
    read (place o) a p = if p = o then a (fun i => i.elim0) else 0 := by
  classical
  change (∑ u : Coord [],
    (matching (fun i => .var (.outputAxis i)) (fun i => .integer (o i).val)).eval
      (lookup p (.cons u .nil) (.cons a .nil)) * a u) = _
  have term (u : Coord []) :=
    matching_eval (fun {k} => @lookup s [C0] k p (.cons u .nil) (.cons a .nil))
      s p o (fun i => .var (.outputAxis i)) (fun i => .integer (o i).val) (fun _ => rfl) (fun _ => rfl)
  simp only [term]
  have he (u : Coord []) : u = fun i => i.elim0 := funext fun i => i.elim0
  split_ifs <;> simp [Coord, he]

def zero : Values P (ComplexTable s) :=
  .bind (.sum .nil (asComplex (.integer 0))) (.ret (.cons .here .nil))

@[simp] theorem zero_eval (w : Tensor P) (o : Coord s) : read zero w o = 0 := by
  change ((0 : ℤ) : ℂ) = 0
  norm_num

def combine (sub : Bool) : TensorMap [ComplexTable s, ComplexTable s] [ComplexTable s] :=
  .bind (.sum (.cons .here (.cons (.next .here) .nil))
    (.mul
      (matching (fun i => .var (.outputAxis i)) (fun i => .var (.inputAxis .here i)))
      (.mul
        (matching (fun i => .var (.outputAxis i)) (fun i => .var (.inputAxis (.next .here) i)))
        (if sub then .sub (.var (.entry .here)) (.var (.entry (.next .here)))
         else .add (.var (.entry .here)) (.var (.entry (.next .here)))))))
    (.ret (.cons .here .nil))

@[simp] theorem combine_eval (sub : Bool) (a b : Tensor (ComplexTable s)) (p : Coord s) :
    ((combine sub).eval (.cons a (.cons b .nil))).get .here p =
      if sub then a p - b p else a p + b p := by
  classical
  change (∑ u : Coord s, ∑ v : Coord s,
    (matching (fun i => .var (.outputAxis i)) (fun i => .var (.inputAxis .here i))).eval
      (lookup p (.cons u (.cons v .nil)) (.cons a (.cons b .nil))) *
    ((matching (fun i => .var (.outputAxis i)) (fun i => .var (.inputAxis (.next .here) i))).eval
      (lookup p (.cons u (.cons v .nil)) (.cons a (.cons b .nil))) *
    ((if sub then .sub (.var (.entry .here)) (.var (.entry (.next .here)))
         else .add (.var (.entry .here)) (.var (.entry (.next .here)))) : Expr (Variable s _) .complex).eval
      (lookup p (.cons u (.cons v .nil)) (.cons a (.cons b .nil))))) = _
  trans ∑ u : Coord s, ∑ v : Coord s,
    (if p = u then 1 else 0 : ℂ) *
      ((if p = v then 1 else 0 : ℂ) * (if sub then a u - b v else a u + b v))
  · refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    rw [matching_eval _ s p u _ _ (fun _ => rfl) (fun _ => rfl),
      matching_eval _ s p v _ _ (fun _ => rfl) (fun _ => rfl)]
    cases sub <;> rfl
  · rw [Finset.sum_eq_single p]
    · simp only [ite_true, one_mul]
      rw [Finset.sum_eq_single p]
      · simp
      · intro i _ h
        simp [Ne.symm h]
      · simp
    · intro i _ h
      simp [Ne.symm h]
    · simp

def sum (fs : List (Values P (ComplexTable s))) : Values P (ComplexTable s) :=
  fs.foldr (fun a b => (a.pairMaps b).pipeMaps (combine false)) zero

@[simp] theorem sum_eval (fs : List (Values P (ComplexTable s))) (w : Tensor P) (o : Coord s) :
    read (sum fs) w o = (fs.map fun f => read f w o).sum := by
  induction fs with
  | nil => simp [sum]
  | cons a fs ih =>
    change read ((a.pairMaps (sum fs)).pipeMaps (combine false)) w o = _
    rw [read_pairKernel, combine_eval, ite_eq_right Bool.false_ne_true, ih]
    rfl

private def coordinates : (s : Shape) → List (Coord s)
  | [] => [fun i => i.elim0]
  | n :: s => (List.finRange n).flatMap fun i => (coordinates s).map fun j => Fin.cases i j

private theorem coordinates_sum {s : Shape} (f : Coord s → ℂ) :
    ((coordinates s).map f).sum = ∑ i, f i := by
  induction s with
  | nil =>
    have e (i : Coord []) : i = fun j => j.elim0 := funext fun j => j.elim0
    simp [coordinates, Coord, e]
  | cons n s ih =>
    have flat (l : List (Fin n)) :
        ((l.flatMap fun i => (coordinates s).map (fun j => Fin.cases i j)).map f).sum =
          (l.map (fun i => ∑ j : Coord s, f (Fin.cases i j))).sum := by
      induction l with
      | nil => rfl
      | cons i l next =>
        simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_map,List.map_cons,
          List.sum_cons,next,ih,Function.comp_apply]
    rw [coordinates,flat, List.finRange, List.map_ofFn, List.sum_ofFn]
    exact (sum_cons f).symm

/-- Compile a static rectangular family of scalar expressions into a tensor. -/
def tabulate (f : Coord s → RowComplexMap P) : Values P (ComplexTable s) :=
  sum ((coordinates s).map fun o => (f o).pipeMaps (place o))

@[simp] theorem tabulate_eval (f : Coord s → RowComplexMap P) (w : Tensor P) (p : Coord s) :
    read (tabulate f) w p = rowComplexAt (f p) w := by
  classical
  simp only [tabulate, sum_eval, List.map_map, Function.comp_apply, read_pipeMaps, place_eval,
    coordinates_sum, rowComplexAt, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  exact congrArg (read (f p) w) (funext fun i => i.elim0)

end
end AlpogeBuckmaster.Translation.AssemblyGamma.NativeTensor
