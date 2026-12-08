import Certificate.CertificateScalarsPeriod
import Translation.ShapeCandidateData

namespace AlpogeBuckmaster.Translation.CertificateScalars
open NumericalCertificates RealNode Breakdown
open private periodInputs periodResidual from Certificate.CertificateScalarsPeriod
open private shapeArgs_eval from Translation.ShapeCandidateData
open private scalar_positive from Translation.ShapeValues
noncomputable section

attribute [local irreducible] Region.Mem

private def origin : Coord [] := fun i => Fin.elim0 i

private theorem singleton_eval (xs : Tuple Tensor [t]) : xs = .cons (xs.get .here) .nil := by
  cases xs with | cons h tail => cases tail; rfl

private theorem periodInputs_eval (t : ShiftEnclosure.Layout) (v : Tensor (ShapeValues.Data t))
    (ε seed σ y h) :
    let xs : Tuple Tensor (ShapeValues.Tests t) := .cons ε (.cons seed (.cons σ (.cons y (.cons h .nil))))
    let table := ShapeValues.shiftData t v
    let p := (ShiftEnclosure.projectSeed t).eval (.cons table (.cons seed .nil))
    (periodInputs t).eval (.cons v xs) =
      ((ShapeValues.frequency t).eval (.cons v p)).append
        (.cons (fun _ => ShiftEnclosure.packedEntry table 0 ScalarField.periodMax.column) (.cons ε .nil)) := by
  intro xs table p
  have projected : (ShapeValues.projectedArgs t).eval (.cons v xs) = .cons v p := by
    unfold ShapeValues.projectedArgs
    rw [TensorMap.pairMaps_eval, TensorMap.pipeMaps_eval]
    rfl
  let bound := ShiftEnclosure.readAt (.here : Slot (ShiftEnclosure.Data t :: ShiftEnclosure.Tests t) _)
    ScalarField.periodMax.column
  have read : bound.eval (.cons table xs) =
      fun _ => ShiftEnclosure.packedEntry table 0 ScalarField.periodMax.column :=
    funext (ShiftEnclosure.readAt_eval _ _ _)
  unfold periodInputs
  simp only [TensorMap.pairMaps_eval, TensorMap.pipeMaps_eval, projected]
  change ((ShapeValues.frequency t).eval (.cons v p)).append
    (.cons (bound.eval (.cons table xs)) (.cons ε .nil)) = _
  rw [read]

private theorem periodResidual_eval (f b e : Tensor R0) (o : Coord []) :
    (periodResidual.eval (.cons f (.cons b (.cons e .nil)))).get .here o = b o - (f o)⁻¹ + e o := by
  change (∑ a : Coord [], ∑ c : Coord [], ∑ d : Coord [],
    (b c - ((1 : ℤ) : ℝ) / f a + e d)) = _
  have coord (u : Coord []) : u = o := by funext i; exact Fin.elim0 i
  have hf (u : Coord []) : f u = f o := congrArg f (coord u)
  have hb (u : Coord []) : b u = b o := congrArg b (coord u)
  have he (u : Coord []) : e u = e o := congrArg e (coord u)
  simp [hf, hb, he, Coord, one_div]

attribute [local irreducible] ShapeCandidate.shapeData ShapeCandidate.baseData ShapeValues.shiftData
  RowActuators.shiftTable ShapeValues.frequency ShiftEnclosure.projectSeed

/-- Taking all positive slacks recovers the weak period bound on the decoded
parameter domain. The cap and the domain are read from the same shift table. -/
theorem period_le_of_passes (s : RowActuators.Layout n) (w : (ShapeCandidate.certificate s).witness)
    (passes : ∀ x, (ShapeCandidate.certificate s).premise.Mem w.val x → (periodCheck s).Mem w.val x)
    (d : ExtendedCertificateData s.rowShift.shift.chart.parameters)
    (q : Fin s.rowShift.shift.chart.parameters → ℝ)
    (hq : q ∈ (ShiftEnclosure.withParameters s.rowShift.shift
      (RowActuators.shiftTable s (ShapeCandidate.baseData s w.val)) d).params) :
    ShapeValues.periodAt s.rowShift.shift (ShapeCandidate.shapeData s w.val) q ≤
      ShiftEnclosure.packedEntry (RowActuators.shiftTable s (ShapeCandidate.baseData s w.val)) 0
        ScalarField.periodMax.column := by
  let t := s.rowShift.shift
  let v := ShapeCandidate.shapeData s w.val
  let table := ShapeValues.shiftData t v
  have table_eq : table = RowActuators.shiftTable s (ShapeCandidate.baseData s w.val) :=
    ShapeCandidate.shift_eq s w.val
  have range := ShiftEnclosure.range_projectSeed t (ShapeValues.shiftWitness t (ShapeCandidate.shapeWitness s w))
  change Set.range (fun (z : Fin t.chart.parameters → ℝ) i =>
    ((ShiftEnclosure.projectSeed t).eval (.cons table (.cons (fun u => z (u 0)) .nil))).get .here (vecCoord i)) =
    (ShiftEnclosure.withParameters t table d).params at range
  have membership : q ∈ (ShiftEnclosure.withParameters t table d).params := by rw [table_eq]; exact hq
  rw [← range] at membership
  obtain ⟨z,hz⟩ := membership
  let seed : Tensor (Vec t.chart.parameters) := fun u => z (u 0)
  let p := (ShiftEnclosure.projectSeed t).eval (.cons table (.cons seed .nil))
  have atCoord (u : Coord [t.chart.parameters]) : p.get .here u = q (u 0) := by
    have hu : vecCoord (u 0) = u := by funext j; exact Fin.cases rfl (fun i => Fin.elim0 i) j
    exact (congrArg (p.get .here) hu.symm).trans (congrFun hz (u 0))
  have projected : p = .cons (fun u => q (u 0)) .nil :=
    (singleton_eval p).trans (congrArg (fun a : Tensor (Vec t.chart.parameters) => Tuple.cons a .nil) (funext atCoord))
  rw [← table_eq]
  apply sub_nonneg.mp
  apply (nonnegative_iff_positive_slack _).2
  intro ε he
  let e : Tensor R0 := fun _ => ε
  let x : Tuple Tensor (ShapeCandidate.Tests s) := .cons e (.cons (fun _ => 0) (.cons (fun _ => 0)
    (.cons (fun _ => 0) (.cons seed (.cons (fun _ => 0) (.cons (fun _ => 0) (.cons (fun _ => 0) .nil)))))))
  have premise : (ShapeCandidate.certificate s).premise.Mem w.val x := by
    unfold Region.Mem
    change (∀ _ : Coord [], 0 < ε) ∧ True
    exact ⟨fun _ => he, trivial⟩
  have test := passes x premise
  unfold Region.Mem periodCheck at test
  dsimp only [x] at test
  rw [TensorMap.pipeMaps_eval, shapeArgs_eval, TensorMap.pipeMaps_eval, periodInputs_eval] at test
  change allPositive [[]] (periodResidual.eval (((ShapeValues.frequency t).eval (.cons v p)).append
    (.cons (fun _ => ShiftEnclosure.packedEntry table 0 ScalarField.periodMax.column) (.cons e .nil)))) at test
  rw [projected] at test
  let f := (ShapeValues.frequency t).eval (.cons v (.cons (fun u => q (u 0)) .nil))
  let budget : Tuple Tensor [R0, R0] :=
    .cons (fun _ => ShiftEnclosure.packedEntry table 0 ScalarField.periodMax.column) (.cons e .nil)
  have output : f.append budget = .cons (f.get .here) budget :=
    congrArg (fun xs : Tuple Tensor [R0] => xs.append budget) (singleton_eval f)
  change allPositive [[]] (periodResidual.eval (f.append budget)) at test
  rw [output] at test
  have pos := scalar_positive _ test origin
  dsimp only [budget] at pos
  rw [periodResidual_eval] at pos
  exact pos

end
end AlpogeBuckmaster.Translation.CertificateScalars
