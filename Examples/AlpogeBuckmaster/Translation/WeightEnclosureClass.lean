import Certificate.WeightEnclosureClass
import Translation.WeightEnclosure
import Batteries.Tactic.OpenPrivate

namespace AlpogeBuckmaster.Translation.WeightEnclosure
open NumericalCertificates RealNode ComplexNode
open private pairFlag representativeFlag tableMatch selectScalar selectClassRows classLabel classPoint
  from Certificate.WeightEnclosureClass
open private sumPositions lookup from NumericalCertificates.Real
open private withVars scalarSlot from NumericalCertificates.DSL
noncomputable section

private theorem representative_cases (l : Label) :
    labelRepresentative l = l ∨ labelRepresentative l = -l := by
  unfold labelRepresentative
  split <;> simp

private theorem representative_idem (l : Label) :
    labelRepresentative (labelRepresentative l) = labelRepresentative l := by
  rcases representative_cases l with h | h
  · exact congrArg labelRepresentative h
  · exact (congrArg labelRepresentative h).trans (labelRepresentative_neg l)

private theorem match_representative (l q : Label) (h : labelRepresentative l = l) :
    q = l ∨ -q = l ↔ labelRepresentative q = l := by
  constructor
  · rintro (rfl | hit)
    · exact h
    · exact (labelRepresentative_neg q).symm.trans ((congrArg labelRepresentative hit).trans h)
  · intro hit
    rcases representative_cases q with hq | hq
    · exact Or.inl (hq.symm.trans hit)
    · exact Or.inr (hq.symm.trans hit)

private theorem pairFlag_eval (a b : Expr V .int) (l : Label)
    (env : ∀ {k}, V k → Scalar k) :
    (pairFlag a b l).eval env = if (a.eval env,b.eval env) = l then 1 else 0 := by
  rcases l with ⟨x,y⟩
  change ((if (a.eval env : ℤ)-x=0 then 1 else 0 : ℤ) : ℝ) *
    ((if (b.eval env : ℤ)-y=0 then 1 else 0 : ℤ) : ℝ) = _
  simp only [sub_eq_zero, Prod.mk.injEq]
  by_cases ha : a.eval env = x <;> by_cases hb : b.eval env = y <;> simp [ha,hb]

private theorem representativeFlag_eval (a b : Expr V .int) (l : Label)
    (env : ∀ {k}, V k → Scalar k) :
    (representativeFlag a b l).eval env =
      if labelRepresentative (a.eval env,b.eval env) = l then 1 else 0 := by
  let q : Label := (a.eval env,b.eval env)
  by_cases hl : labelRepresentative l = l
  · simp only [representativeFlag,ite_eq_left hl]
    have normal (x y : Expr V .real) :
        ((x+(1-x)*y).eval env : ℝ) = x.eval env + (1-x.eval env)*y.eval env := rfl
    rw [normal,pairFlag_eval,pairFlag_eval]
    change (if q = l then 1 else 0) + (1-(if q = l then 1 else 0))*
      (if -q = l then 1 else 0) = (if labelRepresentative q = l then 1 else 0)
    by_cases h : q = l
    · simp [h,hl]
    · by_cases hn : -q = l
      · have hit := (match_representative l q hl).mp (Or.inr hn)
        simp [h,hn,hit]
      · have miss : labelRepresentative q ≠ l :=
          fun hit => ((match_representative l q hl).mpr hit).elim h hn
        simp [h,hn,miss]
  · have notHit : labelRepresentative q ≠ l := by
      intro h
      exact hl (h ▸ representative_idem q)
    simp only [representativeFlag,ite_eq_right hl,
      ite_eq_right (show labelRepresentative (a.eval env,b.eval env) ≠ l from notHit)]
    exact Int.cast_zero

/-- Encode the signed label in the two integer query slots. -/
def classQueryLabel (i : Label) : Tensor (Flags 2) :=
  fun o => if (o 0).val = 0 then i.1 else i.2

private theorem tableMatch_eval (l q : Label) :
    (tableMatch l).eval (.cons (classQueryLabel q) .nil) =
      .cons (fun _ => if labelRepresentative q = l then 1 else 0) .nil := by
  apply congrArg (fun f : Tensor R0 => Tuple.cons f (.nil : Tuple Tensor []))
  funext a
  have difference {V : Kind → Type} (env : ∀ {k}, V k → Scalar k) (x y : Expr V .int) :
      ((x-y).eval env : ℤ) = x.eval env - y.eval env := rfl
  simp only [withVars, Step.eval, selectTensors, Tuple.get, sumPositions, lookup,
    representativeFlag_eval, difference, Expr.eval, indexEq, Expr.fromInteger]
  rw [sumVector]
  simp_rw [sumVector]
  have coordZero (i : Fin 2) (h : 0 < 1) : vecCoord i ⟨0,h⟩ = i := rfl
  have atZero (i : Fin 2) : vecCoord i (0 : Fin 1) = i := rfl
  norm_num [Fin.sum_univ_two, classQueryLabel, lookup, Tuple.get, difference, Expr.eval, coordZero, atZero]

private theorem selectScalar_eval (h x y : ℝ) :
    selectScalar.eval (.cons (fun _ => h) (.cons (fun _ => x) (.cons (fun _ => y) .nil))) =
      .cons (fun _ => h*x+(1-h)*y) .nil := by
  have difference {V : Kind → Type} (env : ∀ {k}, V k → Scalar k) (a b : Expr V .real) :
      ((a-b).eval env : ℝ) = a.eval env - b.eval env := rfl
  apply congrArg (fun f : Tensor R0 => Tuple.cons f (.nil : Tuple Tensor []))
  funext a
  simp only [withVars, scalarSlot, Step.eval, selectTensors, Tuple.get, sumPositions, lookup,
    difference, Expr.eval]
  simp [Coord]

private theorem scalarTuple (out : Tuple Tensor [R0]) :
    out = .cons (fun _ => out.get .here (fun i => Fin.elim0 i)) .nil := by
  cases out with | cons value tail =>
  cases tail
  congr 1
  funext a
  congr 1
  funext i
  exact Fin.elim0 i

private theorem selectClassRows_eval (label : TensorMap Γ [Flags 2])
    (branches : Fin c → TensorMap Γ [R0]) (fallback : Fin c)
    (env : Tuple Tensor Γ) (q : Label) (hlabel : label.eval env = .cons (classQueryLabel q) .nil)
    (rows : List (Label × Fin c)) :
    (selectClassRows label branches fallback rows).eval env =
      (branches (((rows.find? fun p => p.1 == labelRepresentative q).map Prod.snd).getD fallback)).eval env := by
  induction rows with
  | nil => rfl
  | cons row rest ih =>
    obtain ⟨l,i⟩ := row
    unfold selectClassRows
    rw [TensorMap.pipeMaps_eval,TensorMap.pairMaps_eval,TensorMap.pipeMaps_eval,hlabel,
      tableMatch_eval,TensorMap.pairMaps_eval,ih]
    let selected := (((rest.find? fun p => p.1 == labelRepresentative q).map Prod.snd).getD fallback)
    rw [scalarTuple ((branches i).eval env),scalarTuple ((branches selected).eval env)]
    change selectScalar.eval (.cons (fun _ => if labelRepresentative q = l then 1 else 0)
      (.cons (fun _ => ((branches i).eval env).get .here (fun j => Fin.elim0 j))
        (.cons (fun _ => ((branches selected).eval env).get .here (fun j => Fin.elim0 j)) .nil))) = _
    rw [selectScalar_eval]
    by_cases hit : l = labelRepresentative q
    · simpa [hit] using (scalarTuple ((branches i).eval env)).symm
    · simpa [hit,Ne.symm hit,selected] using (scalarTuple ((branches selected).eval env)).symm

theorem classTableMap_eval (s : Layout width c e m) (label : TensorMap Γ [Flags 2])
    (branches : Fin c → TensorMap Γ [R0]) (env : Tuple Tensor Γ) (q : Label)
    (hlabel : label.eval env = .cons (classQueryLabel q) .nil) :
    (classTableMap s label branches).eval env = (branches (s.classOf q)).eval env :=
  selectClassRows_eval label branches s.defaultClass env q hlabel s.classTable

theorem selectClassMap_eval (s : Layout width c e m)
    (branches : Fin c → TensorMap [CVec width,Vec 3] [R0]) (w : Tensor (CVec width))
    (point : Tensor (Vec 3)) (q : Label) :
    (selectClassMap s branches).eval (.cons w (.cons point (.cons (classQueryLabel q) .nil))) =
      (branches (s.classOf q)).eval (.cons w (.cons point .nil)) := by
  unfold selectClassMap
  rw [classTableMap_eval s classLabel _ _ q rfl,TensorMap.pipeMaps_eval]
  rfl

end
end AlpogeBuckmaster.Translation.WeightEnclosure
