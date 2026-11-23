import Certificate.WeightDerivativeBranchMap
import Translation.ChartBoundPoint
import Translation.JetSelectedIndex
import Translation.WeightDerivativeTables
import Translation.WeightDerivativeBoundaryTransfer

namespace AlpogeBuckmaster.Translation.WeightEnclosure
open NumericalCertificates RealNode ComplexNode Splines
open Breakdown Breakdown.CellCert.GivenFields Breakdown.CertCell.Instance
open private derivativeTables derivativePhysical derivativePoint knotValue incidentExpr branchIncidentInputs branchIncidentRows IncidentInputs
  from Certificate.WeightDerivativeBranchMap
open private sumPositions lookup from NumericalCertificates.Real
open private withInputs inputRefs liftRefs withBound withVars scalarSlot restrictIndex from NumericalCertificates.DSL
noncomputable section

def derivativeEnv (w : Tensor (CVec width)) (y : Space) : Tuple Tensor (DerivativeQuery width) :=
  .cons w (.cons (fun u => y (u 0)) .nil)

def branchEnv (c : Tensor (Coeffs nt nx dt dx)) (tk : Tensor (Vec (nt+1)))
    (xk : Tensor (Vec (nx+1))) (P : ChartParams) (upper : Bool) (y : Space) :
    Tuple Tensor (BranchInputs nt nx dt dx) :=
  .cons c (.cons tk (.cons xk (.cons (fun u => y (u 0)) (.cons (fun _ => P.L0)
    (.cons (fun _ => chartT P y) (.cons (fun _ => (heightJet upper).value y)
      (.cons (fun _ => if upper then y 2 else -y 2) .nil)))))))

theorem derivativeTables_eval (b : ScalarBlock width) (w : Tensor (CVec width)) (y : Space) :
    (derivativeTables b).eval (derivativeEnv w y) = scalarTables b w := by
  unfold derivativeTables
  rw [TensorMap.pipeMaps_eval,TensorMap.pipeMaps_eval]
  change (JoinedScalar.unpack ..).eval ((scalarArgs b).eval (.cons w (.cons (fun _ => 0) .nil))) = _
  rw [scalarArgs_eval]
  rfl

private theorem derivativePoint_eval (length : Fin width) (w : Tensor (CVec width)) (y : Space)
    (P : ChartParams) (hL : P.L0 = (w (vecCoord length)).re) :
    (derivativePoint length).eval (derivativeEnv w y) =
      .cons (fun u => y (u 0)) (.cons (fun _ => P.L0) .nil) := by
  let endpoint : Tensor R0 := (CellRows.endpoint (.here : Slot [CVec width] _) length.val).eval
    (.cons w .nil)
  change Tuple.cons (F := Tensor) (a := Vec 3) (fun u => y (u 0)) (.cons endpoint .nil) = _
  have read (a : Coord []) : endpoint a = P.L0 :=
    (CellRows.endpoint_eval (.here : Slot [CVec width] _) (.cons w .nil) length a).trans hL.symm
  rw [funext read]

private theorem derivativePhysical_eval (length : Fin width) (w : Tensor (CVec width)) (y : Space)
    (P : ChartParams) (hL : P.L0 = (w (vecCoord length)).re) :
    (derivativePhysical length).eval (derivativeEnv w y) =
      .cons (fun _ => ‖y‖) (.cons (fun _ => y 2) (.cons (fun _ => chartT P y)
        (.cons (fun _ => heightRatio y) (.cons (fun _ => -heightRatio y)
          (.cons (fun _ => P.L0) (.cons (fun u => y (u 0)) (.cons (fun _ => P.L0) .nil))))))) := by
  unfold derivativePhysical
  rw [TensorMap.pairMaps_eval,derivativePoint_eval _ _ _ _ hL]
  unfold derivativeEnv
  rw [boundCoordinates_eval _ _ _ _ _ hL,← hL]
  rfl

theorem upperBranchInputs_eval (length : Fin width) (b : ScalarBlock width) (w : Tensor (CVec width))
    (P : ChartParams) (y : Space) (hL : P.L0 = (w (vecCoord length)).re) :
    let tables := scalarTables b w
    (upperBranchInputs length b).eval (derivativeEnv w y) =
      branchEnv (tables.get (.next (.next (.next .here)))) (tables.get .here)
        (tables.get (.next .here)) P true y := by
  intro tables
  unfold upperBranchInputs
  rw [TensorMap.pipeMaps_eval,TensorMap.pairMaps_eval,derivativeTables_eval,
    derivativePhysical_eval _ _ _ _ hL]
  dsimp only [tables]
  generalize scalarTables b w = data
  cases data with | cons tk data =>
  cases data with | cons xk data =>
  cases data with | cons xl data =>
  cases data with | cons c data =>
  cases data with | cons cl data =>
  cases data with | cons seed data =>
  cases data
  simp only [branchEnv,heightJet_value,ite_true]
  rfl

theorem lowerBranchInputs_eval (length : Fin width) (b : ScalarBlock width) (w : Tensor (CVec width))
    (P : ChartParams) (y : Space) (hL : P.L0 = (w (vecCoord length)).re) :
    let tables := scalarTables b w
    (lowerBranchInputs length b).eval (derivativeEnv w y) =
      branchEnv (tables.get (.next (.next (.next (.next .here))))) (tables.get .here)
        (tables.get (.next (.next .here))) P false y := by
  intro tables
  unfold lowerBranchInputs
  rw [TensorMap.pipeMaps_eval,TensorMap.pairMaps_eval,derivativeTables_eval,
    derivativePhysical_eval _ _ _ _ hL]
  dsimp only [tables]
  generalize scalarTables b w = data
  cases data with | cons tk data =>
  cases data with | cons xu data =>
  cases data with | cons xk data =>
  cases data with | cons cu data =>
  cases data with | cons c data =>
  cases data with | cons seed data =>
  cases data
  simp only [branchEnv,heightJet_value,Bool.false_eq_true,ite_false]
  change Tuple.cons (F := Tensor) (a := Coeffs b.radial b.lower b.radialDegree b.lowerDegree) c
    (.cons tk (.cons xk (.cons (a := Vec 3) (fun u => y (u 0))
    (.cons (a := R0) (fun _ => P.L0) (.cons (a := R0) (fun _ => chartT P y)
      (.cons (a := R0) (fun _ => -heightRatio y)
        (.cons (a := R0) (fun _ => ∑ _ : Coord [], -(y 2)) .nil))))))) = _
  simp [Coord,Tuple.get]

private theorem incidentExpr_eval (tl tr xl xr t x z : Expr V .real)
    (env : ∀ {k}, V k → Scalar k) :
    (incidentExpr tl tr xl xr t x z).eval env =
      if 0 ≤ (z.eval env : ℝ) ∧ (tl.eval env : ℝ) ≤ t.eval env ∧ (t.eval env : ℝ) ≤ tr.eval env ∧
        (xl.eval env : ℝ) ≤ x.eval env ∧ (x.eval env : ℝ) ≤ xr.eval env then 1 else 0 := by
  have mul (a b : Expr V .real) : (a*b).eval env = (a.eval env : ℝ)*b.eval env := rfl
  have sub (a b : Expr V .real) : (a-b).eval env = (a.eval env : ℝ)-b.eval env := rfl
  simp only [incidentExpr,mul,JetSpline.nonnegativeSide_eval,sub,sub_nonneg]
  by_cases hz : 0 ≤ (z.eval env : ℝ)
  · by_cases ht : (tl.eval env : ℝ) ≤ t.eval env
    · by_cases ht' : (t.eval env : ℝ) ≤ tr.eval env
      · by_cases hx : (xl.eval env : ℝ) ≤ x.eval env <;>
          by_cases hx' : (x.eval env : ℝ) ≤ xr.eval env <;> simp [hz,ht,ht',hx,hx']
      · simp [hz,ht,ht']
    · simp [hz,ht]
  · simp [hz]

private theorem knotValue_eval (k : Slot Γ (Vec (n+1))) (i : Fin (n+1))
    (env : Tuple Tensor Γ) (o : Coord []) :
    (knotValue k i).eval env o = (env.get k) (vecCoord i) :=
  sum_delta_vector_fin (env.get k) i

private def rawBranch (c : Tensor (Coeffs nt nx dt dx)) (tk : Tensor (Vec (nt+1)))
    (xk : Tensor (Vec (nx+1))) (y : Tensor (Vec 3)) (L t x z : ℝ) :
    Tuple Tensor (BranchInputs nt nx dt dx) :=
  .cons c (.cons tk (.cons xk (.cons y (.cons (fun _ => L) (.cons (fun _ => t)
    (.cons (fun _ => x) (.cons (fun _ => z) .nil)))))))

theorem branchIncident_eval (i : Fin nt) (j : Fin nx) (c : Tensor (Coeffs nt nx dt dx))
    (tk : Tensor (Vec (nt+1))) (xk : Tensor (Vec (nx+1))) (y : Tensor (Vec 3)) (L t x z : ℝ) :
    (branchIncident i j).eval (rawBranch c tk xk y L t x z) =
      .cons (fun _ => if 0 ≤ z ∧ t ∈ Set.Icc (tk (vecCoord i.castSucc)) (tk (vecCoord i.succ)) ∧
        x ∈ Set.Icc (xk (vecCoord j.castSucc)) (xk (vecCoord j.succ)) then 1 else 0) .nil := by
  let env := rawBranch c tk xk y L t x z
  let tl : Tensor R0 := (knotValue ((.next .here) : Slot (BranchInputs nt nx dt dx) _) i.castSucc).eval env
  let tr : Tensor R0 := (knotValue ((.next .here) : Slot (BranchInputs nt nx dt dx) _) i.succ).eval env
  let xl : Tensor R0 := (knotValue ((.next (.next .here)) : Slot (BranchInputs nt nx dt dx) _) j.castSucc).eval env
  let xr : Tensor R0 := (knotValue ((.next (.next .here)) : Slot (BranchInputs nt nx dt dx) _) j.succ).eval env
  have ht₁ (u : Coord []) : tl u = tk (vecCoord i.castSucc) := knotValue_eval _ _ _ _
  have ht₂ (u : Coord []) : tr u = tk (vecCoord i.succ) := knotValue_eval _ _ _ _
  have hx₁ (u : Coord []) : xl u = xk (vecCoord j.castSucc) := knotValue_eval _ _ _ _
  have hx₂ (u : Coord []) : xr u = xk (vecCoord j.succ) := knotValue_eval _ _ _ _
  have inputs : (branchIncidentInputs (dt := dt) (dx := dx) i j).eval env =
      .cons (fun _ => tk (vecCoord i.castSucc)) (.cons (fun _ => tk (vecCoord i.succ))
        (.cons (fun _ => xk (vecCoord j.castSucc)) (.cons (fun _ => xk (vecCoord j.succ))
          (.cons (fun _ => t) (.cons (fun _ => x) (.cons (fun _ => z) .nil)))))) := by
    change (Tuple.cons tl (.cons tr (.cons xl (.cons xr (.cons (fun _ => t)
      (.cons (fun _ => x) (.cons (fun _ => z) .nil)))))) : Tuple Tensor IncidentInputs) = _
    rw [funext ht₁,funext ht₂,funext hx₁,funext hx₂]
  change (branchIncident i j).eval env = _
  rw [branchIncident,TensorMap.pipeMaps_eval,inputs]
  simp only [branchIncidentRows, withInputs,inputRefs,liftRefs,withBound,withVars,scalarSlot,
    TensorMap.eval,Step.eval,selectTensors,sumPositions,lookup,Tuple.get,incidentExpr_eval]
  simp only [Expr.eval,lookup,Tuple.get]
  simp [Coord,Set.mem_Icc,and_assoc]

theorem maskBranchValue_eval (inside : Prop) [Decidable inside] (v : ℝ) :
    maskBranchValue.eval (.cons (fun _ => if inside then 1 else 0) (.cons (fun _ => v) .nil)) =
      .cons (fun _ => if inside then v else 0) .nil := by
  change Tuple.cons (F := Tensor) (a := R0) (fun _ =>
    ∑ _ : Coord [], ∑ _ : Coord [], (if inside then 1 else 0) * v) .nil = _
  by_cases h : inside <;> simp [h,Coord]

end
end AlpogeBuckmaster.Translation.WeightEnclosure
