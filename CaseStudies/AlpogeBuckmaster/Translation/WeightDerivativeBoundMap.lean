import Translation.WeightDerivativeBranchMap
import Translation.WeightDerivativeBranchIndices
import Translation.WeightDerivativeOriginMap
import Translation.WeightDerivativeHessianRows
import Translation.WeightDerivativeMaximum
import Translation.WeightCartesianTableJet

namespace AlpogeBuckmaster.Translation.WeightEnclosure
open Breakdown Breakdown.CellCert.GivenFields Breakdown.CertCell.Instance
open NumericalCertificates RealNode ComplexNode Splines
open TensorMap (pipeMaps_eval pairMaps_eval)
open private WeightBranch weightBranches weightBranchNormMap weightInsideNorm weightGradientRows
  weightHessianRows weightRadius withOriginValue from Certificate.WeightDerivativeBoundMap
open private rawBranch from Translation.WeightDerivativeBranchMap
open private sumPositions lookup from NumericalCertificates.Real
open private withInputs inputRefs liftRefs withBound withVars scalarSlot from NumericalCertificates.DSL
open scoped NNReal
noncomputable section

private def cartesianJetEnv (J : ScalarJet) (y : Space) : Tuple Tensor CartesianWeightJet :=
  .cons (fun _ => J.value y) (.cons (fun u => jetGradient J y (u 0))
    (.cons (fun u => jetHessian J y (u 0) (u 1)) .nil))

private theorem weightBranchJet_eval (decay : ℕ) (upper : Bool) (i : Fin nt) (j : Fin nx)
    (c : Tensor (Coeffs nt nx dt dx)) (tk : Tensor (Vec (nt+1))) (xk : Tensor (Vec (nx+1)))
    (P : ChartParams) (y : Space) (hy : y ≠ 0) (hL : 0 < P.L0) :
    (weightBranchJet decay upper i j).eval (branchEnv c tk xk P upper y) =
      cartesianJetEnv (tableCell P decay upper c i.val j.val) y := by
  rw [weightBranchJet,pipeMaps_eval]
  have evaluated := weightTableCartesianJet_eval P decay upper c i j y hL hy
  dsimp only at evaluated
  rw [radialJet_value] at evaluated
  exact evaluated

private theorem weightInsideNorm_eval (decay : ℕ) (upper : Bool) (i : Fin nt) (j : Fin nx)
    (norm : TensorMap CartesianWeightJet [R0]) (sample : ScalarJet → ℝ)
    (c : Tensor (Coeffs nt nx dt dx)) (tk : Tensor (Vec (nt+1))) (xk : Tensor (Vec (nx+1)))
    (P : ChartParams) (y : Space) (hy : y ≠ 0) (hL : 0 < P.L0)
    (norm_eval : ∀ J, norm.eval (cartesianJetEnv J y) = .cons (fun _ => sample J) .nil) :
    let inside := 0 ≤ (if upper then y 2 else -y 2) ∧
      chartT P y ∈ Set.Icc (tk (vecCoord i.castSucc)) (tk (vecCoord i.succ)) ∧
      (heightJet upper).value y ∈ Set.Icc (xk (vecCoord j.castSucc)) (xk (vecCoord j.succ))
    (weightInsideNorm decay upper i j norm).eval (branchEnv c tk xk P upper y) =
      .cons (fun _ => if inside then sample (tableCell P decay upper c i.val j.val) else 0) .nil := by
  intro inside
  unfold weightInsideNorm
  rw [pipeMaps_eval,pairMaps_eval,pipeMaps_eval,weightBranchJet_eval _ _ _ _ _ _ _ _ _ hy hL,
    norm_eval]
  have gate := branchIncident_eval i j c tk xk (fun u => y (u 0)) P.L0 (chartT P y)
    ((heightJet upper).value y) (if upper then y 2 else -y 2)
  change (branchIncident i j).eval (branchEnv c tk xk P upper y) =
    .cons (fun _ => if inside then 1 else 0) .nil at gate
  rw [gate]
  exact maskBranchValue_eval inside (sample (tableCell P decay upper c i.val j.val))

open Classical in
private theorem weightBranchNormMap_eval (length : Fin width) (b : ScalarBlock width) (decay : ℕ)
    (norm : TensorMap CartesianWeightJet [R0]) (sample : ScalarJet → ℝ)
    (w : Tensor (CVec width)) (P : ChartParams) (y : Space)
    (read : P.L0 = (w (vecCoord length)).re) (hL : 0 < P.L0) (hy : y ≠ 0)
    (norm_eval : ∀ J, norm.eval (cartesianJetEnv J y) = .cons (fun _ => sample J) .nil)
    (row : WeightBranch b) :
    let i := branchIndex b w decay row
    (weightBranchNormMap length b decay norm row).eval (derivativeEnv w y) =
      .cons (fun _ => if i.InClosure P y then sample
        (packedCell P b w decay i.1 i.2.1.val i.2.2.val) else 0) .nil := by
  classical
  cases row with
  | inl p =>
    rcases p with ⟨i,j⟩
    dsimp only [weightBranchNormMap]
    rw [pipeMaps_eval,upperBranchInputs_eval _ _ _ _ _ read]
    let tab := scalarTables b w
    have eval := weightInsideNorm_eval decay true i j norm sample
      (tab.get (.next (.next (.next .here)))) (tab.get .here) (tab.get (.next .here))
      P y hy hL norm_eval
    have closure := branchIndex_inl_closure b w decay P y i j
    dsimp only at closure
    rw [eval,closure]
    simp only [branchIndex,Fin.val_cast,packedCell,ite_true,tab]
  | inr p =>
    rcases p with ⟨i,j⟩
    dsimp only [weightBranchNormMap]
    rw [pipeMaps_eval,lowerBranchInputs_eval _ _ _ _ _ read]
    let tab := scalarTables b w
    have eval := weightInsideNorm_eval decay false i j norm sample
      (tab.get (.next (.next (.next (.next .here))))) (tab.get .here) (tab.get (.next (.next .here)))
      P y hy hL norm_eval
    have closure := branchIndex_inr_closure b w decay P y i j
    dsimp only at closure
    rw [eval,closure]
    simp only [branchIndex,Fin.val_cast,packedCell,Bool.false_eq_true,ite_false,tab]

private theorem singleton (r : Tuple Tensor [a]) : r = .cons (r.get .here) .nil := by
  cases r with | cons x tail => cases tail; rfl

private theorem weightBranchMaximumMap_eval (length : Fin width) (b : ScalarBlock width)
    (decay : ℕ) (norm : TensorMap CartesianWeightJet [R0]) (sample : ScalarJet → ℝ)
    (w : Tensor (CVec width)) (P : ChartParams) (y : Space)
    (read : P.L0 = (w (vecCoord length)).re) (hL : 0 < P.L0) (hy : y ≠ 0)
    (norm_eval : ∀ J, norm.eval (cartesianJetEnv J y) = .cons (fun _ => sample J) .nil) :
    (weightBranchMaximumMap length b decay norm).eval (derivativeEnv w y) =
      .cons (fun _ => packedBranchMaximum P b w decay y sample) .nil := by
  classical
  let env := derivativeEnv w y
  let maps := (weightBranches b).map (weightBranchNormMap length b decay norm)
  let rows := (weightBranches b).map (branchIndex b w decay)
  let f (i : ScalarCellIndex (decodeScalar b decay w)) :=
    sample (packedCell P b w decay i.1 i.2.1.val i.2.2.val)
  let mem (i : ScalarCellIndex (decodeScalar b decay w)) := i.InClosure P y
  let out := (maxScalarMaps maps).eval env
  change out = _
  rw [singleton out]
  apply congrArg (fun u : Tensor R0 => Tuple.cons u (.nil : Tuple Tensor []))
  funext a
  rw [maxScalarMaps_eval]
  have atRow (row : WeightBranch b) :
      ((weightBranchNormMap length b decay norm row).eval env).get .here a =
        if mem (branchIndex b w decay row) then f (branchIndex b w decay row) else 0 := by
    exact congrArg (fun u : Tuple Tensor [R0] => u.get .here a)
      (weightBranchNormMap_eval length b decay norm sample w P y read hL hy norm_eval row)
  calc
    maps.foldr (fun g r => max ((g.eval env).get .here a) r) 0 =
        rows.foldr (fun i r => max (if mem i then f i else 0) r) 0 := by
      simp only [maps,rows,List.foldr_map,atRow]
    _ = _ := by
      rw [foldr_max_masked_toNNReal]
      have rowSet : rows.toFinset = Finset.univ := branchIndices_toFinset b w decay
      rw [rowSet]
      rfl

private theorem weightGradientRows_eval (J : ScalarJet) (y : Space) :
    weightGradientRows.eval (cartesianJetEnv J y) = .cons (fun _ => jetGradientNorm J y) .nil := by
  unfold weightGradientRows
  rw [pipeMaps_eval]
  change gradientNormRows.eval (.cons (fun u => jetGradient J y (u 0)) .nil) = _
  simp only [jetGradientNorm,gradientNormRows_eval,Tuple.get]

private theorem weightHessianRows_eval (J : ScalarJet) (y : Space) :
    weightHessianRows.eval (cartesianJetEnv J y) = .cons (fun _ => jetHessianUpper J y) .nil := by
  unfold weightHessianRows
  rw [pipeMaps_eval]
  exact hessianUpperRows_jet_eval J y

private theorem chooseOriginValue_eval (r a b : ℝ) :
    chooseOriginValue.eval (.cons (fun _ => r) (.cons (fun _ => a) (.cons (fun _ => b) .nil))) =
      .cons (fun _ => if r = 0 then a else b) .nil := by
  have div {V : Kind → Type} (x z : Expr V .real) (env : ∀ {k}, V k → Scalar k) :
      (x/z).eval env = (x.eval env : ℝ)/z.eval env := rfl
  have sub {V : Kind → Type} (x z : Expr V .real) (env : ∀ {k}, V k → Scalar k) :
      (x-z).eval env = (x.eval env : ℝ)-z.eval env := rfl
  simp only [chooseOriginValue,withInputs,inputRefs,liftRefs,withBound,withVars,scalarSlot,
    TensorMap.eval,Step.eval,selectTensors,sumPositions,div,sub,lookup,Expr.eval,Tuple.get]
  by_cases hr : r = 0 <;> simp [hr, Coord]

private theorem weightRadius_eval (length : Fin width) (w : Tensor (CVec width))
    (P : ChartParams) (y : Space) (hL : P.L0 = (w (vecCoord length)).re) :
    (weightRadius length).eval (derivativeEnv w y) = .cons (fun _ => ‖y‖) .nil := by
  unfold weightRadius derivativeEnv
  rw [pipeMaps_eval,boundCoordinates_eval _ _ _ _ _ hL]
  rfl

private abbrev zeroCoord : Coord [] := fun i => Fin.elim0 i

private theorem scalar_value (a : Tuple Tensor [R0]) :
    a = .cons (fun _ => a.get .here zeroCoord) .nil := by
  cases a with
  | cons v tail =>
    cases tail
    apply congrArg (fun u : Tensor R0 => Tuple.cons u (.nil : Tuple Tensor []))
    funext o
    exact congrArg v (funext fun i => Fin.elim0 i)

private theorem withOriginValue_eval (length : Fin width) (oa ob : TensorMap (DerivativeQuery width) [R0])
    (w : Tensor (CVec width)) (P : ChartParams) (y : Space)
    (hL : P.L0 = (w (vecCoord length)).re) :
    let env := derivativeEnv w y
    (withOriginValue length oa ob).eval env =
      .cons (fun _ => if y = 0 then (oa.eval env).get .here zeroCoord
        else (ob.eval env).get .here zeroCoord) .nil := by
  intro env
  unfold withOriginValue
  rw [pipeMaps_eval,pairMaps_eval,weightRadius_eval _ _ _ _ hL,pairMaps_eval,
    scalar_value (oa.eval env),scalar_value (ob.eval env)]
  simp only [Tuple.append,Tuple.get,chooseOriginValue_eval,norm_eq_zero]

/-- Evaluate the same closed incident-cell maximum, using the packed origin
formula at zero. -/
theorem packedGradientBoundMap_eval (length : Fin width) (b : ScalarBlock width) (decay : ℕ)
    (w : Tensor (CVec width)) (P : ChartParams) (y : Space)
    (hL : P.L0 = (w (vecCoord length)).re) (hpos : 0 < P.L0) :
    (packedGradientBoundMap length b decay).eval (derivativeEnv w y) =
      .cons (fun _ => packedGradientBound P b w decay y) .nil := by
  rw [packedGradientBoundMap,withOriginValue_eval _ _ _ _ P y hL]
  by_cases hy : y = 0
  · simp only [packedGradientBound,hy,ite_true]
    change Tuple.cons (F := Tensor) (a := R0) (fun _ =>
      ((packedOriginGradientBoundMap length b decay).eval
        (.cons w (.cons (fun u => (0 : Space) (u 0)) .nil))).get .here zeroCoord) .nil = _
    rw [packedOriginGradientBoundMap_eval length b decay w 0 P hL]
    rfl
  · simp only [packedGradientBound,hy,ite_false]
    rw [weightBranchMaximumMap_eval length b decay weightGradientRows (fun J => jetGradientNorm J y)
      w P y hL hpos hy (fun J => weightGradientRows_eval J y)]
    rfl

theorem packedHessianBoundMap_eval (length : Fin width) (b : ScalarBlock width)
    (w : Tensor (CVec width)) (P : ChartParams) (y : Space)
    (hL : P.L0 = (w (vecCoord length)).re) (hpos : 0 < P.L0) :
    (packedHessianBoundMap length b).eval (derivativeEnv w y) =
      .cons (fun _ => packedHessianBound P b w y) .nil := by
  rw [packedHessianBoundMap,withOriginValue_eval _ _ _ _ P y hL]
  by_cases hy : y = 0
  · simp only [packedHessianBound,hy,ite_true]
    rfl
  · simp only [packedHessianBound,hy,ite_false]
    rw [weightBranchMaximumMap_eval length b 0 weightHessianRows (fun J => jetHessianUpper J y)
      w P y hL hpos hy (fun J => weightHessianRows_eval J y)]
    rfl

end
end AlpogeBuckmaster.Translation.WeightEnclosure
