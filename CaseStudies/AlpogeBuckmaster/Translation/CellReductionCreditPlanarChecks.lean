import Translation.CellReductionCreditPlanar
import Auxiliary.ShiftMesh
import Auxiliary.RowFamily

namespace AlpogeBuckmaster.Translation.CellReductionCredit
open NumericalCertificates RealNode ComplexNode Breakdown.CertCell
open CellCalculusRecord (PatchLayout)
open private read single static static_eval slack testVector traceVector endpoint fromKernel
  intSum segmentMap from Translation.CellReductionCreditPlanar
open private member_of_fold from Auxiliary.CellMesh
open private segmentIds from Translation.CreditPatchTrace
open private testArgs inverseArgs from Auxiliary.CreditTestForm
open private lookup from NumericalCertificates.Real
open TensorMap (pipeMaps_eval pairMaps_eval)
noncomputable section

private def scalarCoord : Coord [] := fun i => i.elim0

private theorem readTuple (v : TensorMap [P] [A]) (w : Tensor P) :
    v.eval (.cons w .nil) = .cons (read v w) .nil := single _

private theorem realScalar (x : Tensor R0) : x = fun _ => x scalarCoord := by
  funext o
  exact congrArg x (funext fun i => i.elim0)

private theorem scalarTuple (v : TensorMap [P] [R0]) (w : Tensor P) :
    v.eval (.cons w .nil) = .cons (fun _ => read v w scalarCoord) .nil := by
  rw [readTuple]
  exact congrArg (fun x => Tuple.cons x .nil) (realScalar _)

private theorem endpoint_eval (l : PatchLayout P) (w : Tensor P) (i : Fin (l.segments+1)) :
    (endpoint l i).eval (.cons w .nil) = .cons (fun _ => read (A := Vec (l.segments+1)) l.knots w (vecCoord i)) .nil := by
  rw [endpoint,pipeMaps_eval,readTuple]
  change Tuple.cons ((ShiftEnclosure.readAt (.here : Slot [Vec (l.segments+1)] _) i).eval
    (.cons (read l.knots w) .nil)) .nil = _
  congr 1
  funext o
  rw [ShiftEnclosure.readAt_eval]
  simp [ShiftEnclosure.packedEntry,i.isLt]
  rfl

private def pad {A : Type} [Zero A] {n m : ℕ} (x : Fin n → A) (i : Fin m) : A :=
  if h : i.val < n then x ⟨i.val,h⟩ else 0

private theorem pad_cast {A : Type} [Zero A] (h : n ≤ m) (x : Fin n → A) (i : Fin n) :
    pad x (i.castLE h) = x i := by simp [pad,i.isLt]

private def queries (t g : ℕ) (ε : ℝ) (x : Fin m → ℝ) (v : Fin n → ℂ) : Tuple Tensor (Tests t g) :=
  .cons (fun _ => ε) (.cons (fun o => pad x (o 0)) (.cons (fun o => pad v (o 0)) .nil))

private theorem slack_eval (w : Tensor P) (ε : ℝ) (x : Fin m → ℝ) (v : Fin n → ℂ) :
    (slack (t := t) (g := g)).eval (.cons w (queries t g ε x v)) = .cons (fun _ => ε) .nil :=
  rfl

private theorem testVector_eval (w : Tensor P) (hm : m ≤ t) (ε : ℝ)
    (x : Fin m → ℝ) (v : Fin n → ℂ) :
    (testVector m (g := g)).eval (.cons w (queries t g ε x v)) = .cons (fun o => x (o 0)) .nil := by
  change Tuple.cons (F := Tensor) (a := Vec m) (fun o =>
    ∑ u : Coord [t], pad x (u 0) * (((if ((o 0).val : ℤ) - (u 0).val = 0 then 1 else 0 : ℤ) : ℝ))) .nil = _
  congr 1
  funext o
  rw [sumVector]
  let i := o 0
  change (∑ j : Fin t, pad x j * (((if (i.val : ℤ) - j.val = 0 then 1 else 0 : ℤ) : ℝ))) = x i
  rw [Finset.sum_eq_single (i.castLE hm)]
  · have same : (i.val : ℤ) - (i.castLE hm).val = 0 := sub_self _
    simpa [same] using pad_cast hm x i
  · intro j _ he
    have ne : (i.val : ℤ) ≠ j.val := by
      exact_mod_cast (fun e => he (Fin.ext e.symm) : i.val ≠ j.val)
    simp [sub_eq_zero,ne]
  · simp

private theorem traceVector_eval (w : Tensor P) (hn : n ≤ g) (ε : ℝ)
    (x : Fin m → ℝ) (v : Fin n → ℂ) :
    (traceVector n (t := t)).eval (.cons w (queries t g ε x v)) = .cons (fun o => v (o 0)) .nil := by
  let env := Tuple.cons w (queries t g ε x v)
  let slot : Slot (P :: Tests t g) (CVec g) := .next (.next (.next .here))
  change Tuple.cons ((RowFamily.takePrefix (k := n) slot).eval env) .nil = _
  congr 1
  funext o
  let i : Fin n := o 0
  have eq : o = vecCoord i := by
    funext j
    exact Fin.cases rfl (fun k => k.elim0) j
  calc
    _ = (RowFamily.takePrefix (k := n) slot).eval env (vecCoord i) := congrArg _ eq
    _ = env.get slot (vecCoord (i.castLE hn)) := RowFamily.takePrefix_eval slot env hn i
    _ = v (o 0) := pad_cast hn v i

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

private theorem selectIndex (f : Fin n → ℤ) (i : Fin n) :
    (∑ a : Fin n, (if (i.val : ℤ)-a.val=0 then 1 else 0) * f a) = f i := by
  rw [Finset.sum_eq_single i]
  · simp
  · intro a _ ne
    have valueNe : i.val ≠ a.val := fun eq => ne (Fin.ext eq.symm)
    have castNe : (i.val : ℤ) ≠ a.val := by exact_mod_cast valueNe
    simp [sub_eq_zero,castNe]
  · simp

private theorem segmentMap_eval (p : PatchLayout P) (w : Tensor P) :
    (segmentMap p).eval (.cons w .nil) = .cons (segmentIds p.shape) .nil := by
  have coeff : ((segmentMap p).eval (.cons w .nil)).get .here = segmentIds p.shape := by
    funext o
    change (intSum p.dataCount (fun a => .mul (.delta (.sub (.var (.outputAxis 0)) (.integer a.val)))
        (.integer (p.dataOf a).1.val))).eval (lookup o .nil .nil) = (p.dataOf (o 0)).1.val
    rw [eval_intSum]
    exact selectIndex (fun a : Fin p.dataCount => (p.dataOf a).1.val) (o 0)
  rw [single ((segmentMap p).eval (.cons w .nil)),coeff]

attribute [local irreducible] Region.Mem

private theorem checkedRegion (ps : Fin n → PlanarProgram P t g)
    (w : (certificate ps).witness) (j : Fin n) (r : Region P (Tests t g))
    (mem : r ∈ (ps j).checks) (ε : ℝ) (he : 0 < ε) (x : Fin a → ℝ) (v : Fin b → ℂ) :
    r.Mem w.val (queries t g ε x v) := by
  have prem : (certificate ps).premise.Mem w.val (queries t g ε x v) := by
    unfold certificate Region.Mem
    exact ⟨fun _ => he,trivial⟩
  exact member_of_fold _ _ _ _ (w.property _ prem) _ (List.mem_flatMap.mpr ⟨j,List.mem_finRange j,mem⟩)

private theorem kernel_mem {ss : List Shape} (values : TensorMap (P :: Tests t g) Δ)
    (kernel : TensorMap Δ (ss.map fun s => (⟨.real,s⟩ : TensorTy)))
    (w : Tensor P) (q : Tuple Tensor (Tests t g)) :
    (fromKernel values kernel).Mem w q ↔
      allPositive ss (kernel.eval (values.eval (.cons w q))) := by
  unfold fromKernel Region.Mem
  rw [pipeMaps_eval]

private theorem headPositive {S : Shape} {ss : List Shape}
    (x : Tuple Tensor ((S :: ss).map fun s => (⟨.real,s⟩ : TensorTy)))
    (h : allPositive (S :: ss) x) (o : Coord S) : 0 < x.get .here o := by
  cases x with | cons a rest => exact h.1 o

private theorem geometry_of_mem (s : PlanarProgram P t g) (w : Tensor P)
    (q : Tuple Tensor (Tests t g)) (h : s.geometryCheck.Mem w q) :
    CreditPatch.GeometryChecks (s.patch.tables w).knots (s.patch.tables w).height (s.patch.tables w).charge := by
  simp only [PlanarProgram.geometryCheck,kernel_mem,static_eval,pairMaps_eval] at h
  rw [readTuple s.patch.knots,scalarTuple s.patch.height,scalarTuple s.patch.charge] at h
  exact h

private theorem form_of_mem (s : PlanarProgram P t g) (w : Tensor P) (ε : ℝ)
    (x : Fin s.patch.tests → ℝ) (v : Fin s.patch.dataCount → ℂ)
    (h : s.formCheck.Mem w (queries t g ε x v)) :
    allPositive [[s.patch.tests,s.patch.tests],[]]
      ((CreditPatch.testFormResiduals s.patch.tests).eval (testArgs (s.patch.tables w).form x ε)) := by
  simp only [PlanarProgram.formCheck,kernel_mem,static_eval,pairMaps_eval,
    readTuple s.patch.form,testVector_eval w s.testFits,slack_eval,Tuple.append] at h
  exact h

private theorem inverse_of_mem (s : PlanarProgram P t g) (w : Tensor P) (ε : ℝ)
    (x : Fin s.patch.tests → ℝ) (v : Fin s.patch.dataCount → ℂ)
    (h : s.inverseCheck.Mem w (queries t g ε x v)) :
    allPositive [[]] ((CreditPatch.inverseResiduals s.patch.tests).eval
      (inverseArgs (s.patch.tables w).form (s.patch.tables w).inverse ε)) := by
  simp only [PlanarProgram.inverseCheck,kernel_mem,static_eval,pairMaps_eval,
    readTuple s.patch.form,readTuple s.patch.inverse,slack_eval,Tuple.append] at h
  exact h

attribute [local irreducible] CreditPatch.energyResidual in
private theorem energy_of_mem (s : PlanarProgram P t g) (w : Tensor P) (ε : ℝ)
    (x : Fin s.patch.tests → ℝ) (v : Fin s.patch.dataCount → ℂ)
    (links : s.Links w) (h : s.energyCheck.Mem w (queries t g ε x v)) :
    0 < ((CreditPatch.energyResidual s.patch.tests s.patch.label.2).eval
      (CreditPatch.energyArgs (s.patch.tables w).form x
        (read (A := Vec (s.patch.segments+1)) s.patch.knots w (vecCoord 0))
        (read (A := Vec (s.patch.segments+1)) s.patch.knots w (vecCoord (Fin.last s.patch.segments)))
        (s.patch.tables w).height (s.patch.tables w).charge (s.patch.decode w).testSlope ε)).get
      .here scalarCoord := by
  have low := endpoint_eval s.patch w (0 : Fin (s.patch.segments+1))
  have high := endpoint_eval s.patch w (Fin.last s.patch.segments)
  change (endpoint s.patch 0).eval (.cons w .nil) = _ at low
  change (endpoint s.patch s.patch.segments).eval (.cons w .nil) = _ at high
  simp only [PlanarProgram.energyCheck,kernel_mem,static_eval,pairMaps_eval,
    readTuple s.patch.form,low,high,scalarTuple s.patch.height,scalarTuple s.patch.charge,
    readTuple s.slope,links.slope,testVector_eval w s.testFits,slack_eval,Tuple.append] at h
  exact headPositive _ h scalarCoord

private theorem dominance_of_mem (s : PlanarProgram P t g) (w : Tensor P) (ε : ℝ)
    (x : Fin s.patch.tests → ℝ) (v : Fin s.patch.dataCount → ℂ)
    (h : s.dominanceCheck.Mem w (queries t g ε x v)) :
    0 < ((CreditPatch.creditMargin s.patch.tests s.patch.dataCount).eval
      (.cons (s.patch.tables w).inverse (.cons (s.patch.tables w).trace
        (.cons (s.patch.creditData w) (.cons (fun o => v (o 0)) (.cons (fun _ => ε) .nil)))))).get
      .here scalarCoord := by
  simp only [PlanarProgram.dominanceCheck,kernel_mem,static_eval,pairMaps_eval,readTuple s.patch.inverse,
    readTuple s.patch.trace,readTuple s.patch.credit,traceVector_eval w s.dataFits,slack_eval,Tuple.append] at h
  exact headPositive _ h scalarCoord

private theorem trace_of_mem (s : PlanarProgram P t g) (w : Tensor P) (ε : ℝ)
    (x : Fin s.patch.tests → ℝ) (v : Fin s.patch.dataCount → ℂ) (r : Fin s.patch.segments)
    (links : s.Links w) (h : (s.traceCheck r).Mem w (queries t g ε x v))
    (i : Fin s.patch.tests) (e : Fin (s.patch.dr+4)) :
    let d := s.patch.tables w
    0 < ((CreditPatch.traceResiduals s.patch.tests s.patch.dataCount (s.patch.dr+3) r.val).eval
      (.cons d.trace (.cons (segmentIds s.patch.shape)
        (.cons (CreditPatch.physicalBottomCoefficients d.geometryPatch d.tests)
          (.cons (CreditPatch.segmentTraceTable s.patch.shape (s.patch.dr+4) d.side)
            (.cons (fun _ => ε) .nil)))))).get .here (pairCoord i e) := by
  simp only [PlanarProgram.traceCheck,kernel_mem,static_eval,pairMaps_eval,readTuple s.patch.trace,
    segmentMap_eval,readTuple s.bottom,readTuple s.sideTrace,links.bottom,links.sideTrace,slack_eval,Tuple.append] at h
  exact headPositive _ h (pairCoord i e)

/-- Every planar residual is checked on the exact data used to make the
patch and its credit matrix. -/
theorem planar_of_witness (ps : Fin n → PlanarProgram P t g) (w : (certificate ps).witness)
    (j : Fin n) (links : (ps j).Links w.val) :
    CreditPatch.PlanarChecks ((ps j).patch.tables w.val) ((ps j).patch.creditData w.val) := by
  let s := ps j
  let p := s.patch
  have check (r : Region P (Tests t g)) (h : r ∈ s.checks) (ε)
      (he : 0 < ε) (x : Fin p.tests → ℝ) (v : Fin p.dataCount → ℂ) :=
    checkedRegion ps w j r h ε he x v
  refine ⟨geometry_of_mem s w.val _
    (check s.geometryCheck (by simp [PlanarProgram.checks]) 1 zero_lt_one (fun _ => 0) (fun _ => 0)),
    ⟨?_,?_⟩,?_,?_,?_⟩
  · intro x ε he
    exact form_of_mem s w.val ε x _ (check s.formCheck (by simp [PlanarProgram.checks]) ε he x (fun _ => 0))
  · intro ε he
    exact inverse_of_mem s w.val ε _ _
      (check s.inverseCheck (by simp [PlanarProgram.checks]) ε he (fun _ => 0) (fun _ => 0))
  · intro x ε he
    exact energy_of_mem s w.val ε x _ links
      (check s.energyCheck (by simp [PlanarProgram.checks]) ε he x (fun _ => 0))
  · intro v ε he
    exact dominance_of_mem s w.val ε _ v
      (check s.dominanceCheck (by simp [PlanarProgram.checks]) ε he (fun _ => 0) v)
  · intro r ε he i e
    have hr : s.traceCheck r ∈ s.checks := by
      unfold PlanarProgram.checks
      iterate 5 apply List.mem_cons_of_mem
      exact List.mem_map.mpr ⟨r,List.mem_finRange r,rfl⟩
    exact trace_of_mem s w.val ε _ _ r links
      (check (s.traceCheck r) hr ε he (fun _ => 0) (fun _ => 0)) i e

end
end AlpogeBuckmaster.Translation.CellReductionCredit
