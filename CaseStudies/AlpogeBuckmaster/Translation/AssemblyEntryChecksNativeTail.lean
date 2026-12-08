import Translation.ModeBounds
import Translation.AssemblyEliminationTail
import Translation.TreeCandidateProgramTools
import Translation.CellReductionPivotArithmetic
import Translation.TreeGaugeStack

namespace AlpogeBuckmaster.Translation.AssemblyEntryChecksNative

open NumericalCertificates RealNode TreeCandidate.Program
open Breakdown.CellCert.CellAnalysis (CellBox)
open Breakdown.CertCell Assembly AssemblyElimination TailBand ModeBounds
noncomputable section

abbrev R4 := [R0,R0,R0,R0]
abbrev R8 := R4 ++ R4
abbrev R10 := R8 ++ [R0,R0]
abbrev TailCosts := [R0,R0,R0,R0,R0,R0]

private def tuple3 : TensorMap R4 [R0,R0,R0] :=
  tensorMap [a,b,c,_d] => yieldTensors [a,b,c]

private def mainMarginView (axis : Bool) (degree : ℕ) (azimuth : ℤ)
    (wall : TensorMap [P] R4) (floor : TensorMap [P] [R0,R0])
    (budget : TensorMap [P] R8) : Values P R0 :=
  let zero := CellReductionCredit.constant (P := P) 0
  let mode := CellReductionCredit.constant (P := P) azimuth
  let gains := (((wall.pairMaps mode).pairMaps zero).pipeMaps (ModeBounds.tailGains axis degree)).pipeMaps tuple3
  let rawBudget : TensorMap [P] R10 := floor.pairMaps budget
  ((rawBudget.pairMaps gains).pairMaps zero).pipeMaps ModeBounds.tailBudget

private def scalarProjection (a : TensorMap [P] ts) (i : Slot ts R0) : Values P R0 :=
  a.pipeMaps (.ret (.cons i .nil))

private theorem scalarProjection_eval (a : TensorMap [P] ts) (i : Slot ts R0) (w : Tensor P) :
    CellReductionCredit.scalarAt (scalarProjection a i) w =
      (a.eval (.cons w .nil)).get i CellReductionCredit.scalarCoord := by
  unfold CellReductionCredit.scalarAt scalarProjection
  rw [TensorMap.pipeMaps_eval]
  rfl

private def budgetIndex : Fin 8 → Slot R8 R0 :=
  ![.here, .next .here, .next (.next .here), .next (.next (.next .here)),
    .next (.next (.next (.next .here))), .next (.next (.next (.next (.next .here)))),
    .next (.next (.next (.next (.next (.next .here))))),
    .next (.next (.next (.next (.next (.next (.next .here))))))]

private def costIndex : Fin 6 → Slot TailCosts R0 :=
  ![.here, .next .here, .next (.next .here), .next (.next (.next .here)),
    .next (.next (.next (.next .here))), .next (.next (.next (.next (.next .here))))]

private def marginScalars (main : Values P R0) (budget : TensorMap [P] R8)
    (cost : TensorMap [P] TailCosts) : Fin 5 → Values P R0 :=
  let b j := scalarProjection budget (budgetIndex j)
  let c j := scalarProjection cost (costIndex j)
  let add := CellReductionPivot.binary .add
  let sub := CellReductionPivot.binary .sub
  let strain := sub (add (add (add (b 1) (b 3)) (b 5)) (b 7)) (add (add (c 0) (c 1)) (c 2))
  let curl := sub (b 0) (c 5)
  let velocity := sub (add (add (b 2) (b 4)) (b 6)) (add (c 3) (c 4))
  ![main, strain, c 5, curl, velocity]

/-- Use the native wall, cell floors, packed budget, and packed cost columns.
The same physical eigenvalue formula supplies the Hessian, curl and velocity gains. -/
def tailMarginsView (axis : Bool) (degree : ℕ) (azimuth : ℤ)
    (wall : TensorMap [P] R4) (floor : TensorMap [P] [R0,R0])
    (budget : TensorMap [P] R8) (cost : TensorMap [P] TailCosts) : Values P (Vec 5) :=
  TreeGaugePhysical.stackScalars (marginScalars (mainMarginView axis degree azimuth wall floor budget) budget cost)

abbrev r (x : ℝ) : Tensor R0 := fun _ => x

private def budgetTuple (b : TailBudget) : Tuple Tensor R8 :=
  .cons (r b.curlAbsorb) (.cons (r b.gradAbsorb) (.cons (r b.velAbsorb) (.cons (r b.gradPotential)
    (.cons (r b.velPotential) (.cons (r b.gradLeak) (.cons (r b.velLeak) (.cons (r b.globalLeak) .nil)))))))

private def costTuple (sc sp sr vpCost vr vc : ℝ) : Tuple Tensor TailCosts :=
  .cons (r sc) (.cons (r sp) (.cons (r sr) (.cons (r vpCost) (.cons (r vr) (.cons (r vc) .nil)))))

private theorem marginScalars_eval (main : Values P R0) (budget : TensorMap [P] R8)
    (cost : TensorMap [P] TailCosts) (w : Tensor P) (b : TailBudget) (sc sp sr vpCost vr vc : ℝ)
    (hb : budget.eval (.cons w .nil) = budgetTuple b)
    (hc : cost.eval (.cons w .nil) = costTuple sc sp sr vpCost vr vc) (i : Fin 5) :
    CellReductionCredit.scalarAt (marginScalars main budget cost i) w =
      ![CellReductionCredit.scalarAt main w,
        b.gradAbsorb + b.gradPotential + b.gradLeak + b.globalLeak - (sc + sp + sr),
        vc, b.curlAbsorb - vc, b.velAbsorb + b.velPotential + b.velLeak - (vpCost + vr)] i := by
  fin_cases i <;> simp [marginScalars, scalarProjection_eval, hb, hc, budgetIndex, costIndex,
    budgetTuple, costTuple, Tuple.get, CellReductionPivot.Arithmetic.scalar]

set_option maxHeartbeats 500000 in
theorem tailMarginsView_eval (axis : Bool) (degree : ℕ) (azimuth : ℤ)
    (wall : TensorMap [P] R4) (floor : TensorMap [P] [R0,R0])
    (budget : TensorMap [P] R8) (cost : TensorMap [P] TailCosts) (w : Tensor P)
    (K : CellBox) (b : TailBudget) (sc sp sr vpCost vr vc : ℝ)
    (ha : axis = true ↔ K.IsAxis)
    (hw : wall.eval (.cons w .nil) = .cons (r K.r₁) (.cons (r K.r₂) (.cons (r K.z₁) (.cons (r K.z₂) .nil))))
    (hf : floor.eval (.cons w .nil) = .cons (r b.hessFloor) (.cons (r b.curlGradFloor) .nil))
    (hb : budget.eval (.cons w .nil) = budgetTuple b)
    (hc : cost.eval (.cons w .nil) = costTuple sc sp sr vpCost vr vc) :
    read (tailMarginsView axis degree azimuth wall floor budget cost) w = fun o =>
      ![b.hessFloor * hessTailGain K degree azimuth -
          (b.gradCharge K degree azimuth + b.gradPotential + b.gradLeak + b.globalLeak +
            b.velCharge / velTailGain K degree),
        b.gradAbsorb + b.gradPotential + b.gradLeak + b.globalLeak - (sc + sp + sr),
        vc, b.curlAbsorb - vc, b.velAbsorb + b.velPotential + b.velLeak - (vpCost + vr)] (o 0) := by
  have gains :
      (((wall.pairMaps (CellReductionCredit.constant azimuth)).pairMaps
        (CellReductionCredit.constant 0)).pipeMaps (tailGains axis degree)).eval (.cons w .nil) =
      (tailGains axis degree).eval (tailGainsArgs K azimuth 0) := by
    simp only [TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval, hw,
      CellReductionCredit.scalarAt_eval (CellReductionCredit.constant _), CellReductionCredit.constant_eval]
    rfl
  have main :
      ((((floor.pairMaps budget).pairMaps
        ((((wall.pairMaps (CellReductionCredit.constant azimuth)).pairMaps
          (CellReductionCredit.constant 0)).pipeMaps (tailGains axis degree)).pipeMaps tuple3)).pairMaps
            (CellReductionCredit.constant 0)).pipeMaps tailBudget).eval (.cons w .nil) =
      tailBudget.eval (tailBudgetArgs b (hessTailGain K degree azimuth)
        (curlTailGain K degree azimuth) (velTailGain K degree) 0) := by
    simp only [TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval, hf, hb, gains,
      tailGains_eval axis degree K azimuth 0 ha,
      CellReductionCredit.scalarAt_eval (CellReductionCredit.constant _), CellReductionCredit.constant_eval]
    rfl
  have mainValue : CellReductionCredit.scalarAt (mainMarginView axis degree azimuth wall floor budget) w =
      b.hessFloor * hessTailGain K degree azimuth -
        (b.gradCharge K degree azimuth + b.gradPotential + b.gradLeak + b.globalLeak +
          b.velCharge / velTailGain K degree) := by
    unfold CellReductionCredit.scalarAt mainMarginView
    rw [main, ModeBounds.tailBudget_eval]
    simp only [add_zero]
    rfl
  funext o
  let i : Fin 5 := o 0
  have eta : vecCoord i = o := by
    funext j
    have hj : j = 0 := Fin.eq_zero j
    subst j
    rfl
  rw [← eta, tailMarginsView, TreeGaugePhysical.stackScalars_read]
  have h := marginScalars_eval (mainMarginView axis degree azimuth wall floor budget)
    budget cost w b sc sp sr vpCost vr vc hb hc i
  rw [mainValue] at h
  exact h

end
end AlpogeBuckmaster.Translation.AssemblyEntryChecksNative
