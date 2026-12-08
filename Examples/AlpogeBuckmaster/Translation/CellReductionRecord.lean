import Translation.CellReduction
import Translation.CellCalculusRecordReductionPreserve
import Translation.CellLeafCandidate
import Translation.EntryChargeDataInputs

namespace AlpogeBuckmaster.Translation.CellReduction
open NumericalCertificates RealNode Breakdown.CertCell Breakdown.CertCell.CellCalculus
open Breakdown.CellCert.CellAnalysis
open CellCalculusRecord (FiniteLayout project projection_tuple)
open private box from Translation.CellLeafQuery
noncomputable section

variable {P : TensorTy} {n k : ℕ} {s : RowShift.Layout n}

private def wallVector (K : Fin n) : TensorMap [CellMesh.Data n] [Vec 4] :=
  tensorMap [w] =>
    letTensor walls : Vec 4 := ∑ᵀ (i) over [w[j] as z] => δ[j, .integer (4*K.val)+i] * z.re;
    yieldTensors [walls]

private theorem wallVector_eval (w : Tensor (CellMesh.Data n)) (K : Fin n) (i : Fin 4) :
    ((wallVector K).eval (.cons w .nil)).get .here (vecCoord i) = CellMesh.readWall w (CellMesh.wall K i) := by
  have address : ((4*K.val : ℕ) : ℤ) + (i.val : ℤ) = ((CellMesh.wall K i).val : ℤ) := by
    simp [CellMesh.wall]
  change (∑ j : Coord [4*n],
    ((if (j 0).val - (((4*K.val : ℕ) : ℤ) + (i.val : ℤ)) = 0 then 1 else 0 : ℤ) : ℝ) * (w j).re) = _
  rw [address]
  exact CellRows.endpoint_eval (.here : Slot [CellMesh.Data n] _) (.cons w .nil) (CellMesh.wall K i) (fun j => j.elim0)

def recordWalls (l : FiniteLayout P s k) (K : Fin n) : TensorMap [P] [Vec 4] :=
  l.toLayout.walls.pipeMaps (wallVector K)

theorem recordWalls_eq (l : FiniteLayout P s k) (w : Tensor P) (K : Fin n) :
    CellLeafQuery.decodeBox (recordWalls l K) w = (l.toLayout.mesh w).box K := by
  unfold CellLeafQuery.decodeBox box recordWalls
  rw [TensorMap.pipeMaps_eval, projection_tuple, l.toLayout.walls_eq]
  simp only [wallVector_eval]
  rfl

structure CoefficientFields (P : TensorTy) (s : RowShift.Layout n) (k : ℕ) where
  hessian : ∀ K, (s.mesh.cells K).resolved → TensorMap (CellLeafProgram.CoeffQuery P k) [Vec 2]
  lower : ∀ K, (s.mesh.cells K).resolved → TensorMap (CellLeafProgram.CoeffQuery P k) [Vec 3]

def recordSource (l : FiniteLayout P s k) (c : CoefficientFields P s k) : CellLeaf.CandidateSources l.leaf k where
  walls := recordWalls l
  hessian := c.hessian
  lower := c.lower
  charges K i := EntryChargeData.modeFieldsOnInput (EntryChargeData.classRow l.chargeKey i.val)
    (l.chargeCorners K) (l.toLayout.endpoints K)

def recordPrograms (l : FiniteLayout P s k) (domain : Region P [Vec k])
    (c : CoefficientFields P s k) (ch : ChargeFields P) (b : BasisFields P n) : Programs P n k :=
  ⟨l.leaf, domain, recordSource l c, ch, l.box, b⟩

/-- Project record walls and charge coordinates from the original instance
rows and the shared appended cell tables. -/
def reductionPrograms (base : InstanceData.Reduction.Layout n width c e m) (extra : ℕ)
    (l : FiniteLayout (Data base extra) (InstanceData.Reduction.rowLayout base).rowShift
      (InstanceData.Reduction.parameters base))
    (domain : Region (Data base extra) [Vec (InstanceData.Reduction.parameters base)])
    (coef : CoefficientFields (Data base extra) (InstanceData.Reduction.rowLayout base).rowShift
      (InstanceData.Reduction.parameters base))
    (ch : ChargeFields (Data base extra)) (basis : BasisFields (Data base extra) n) :
    Programs (Data base extra) n (InstanceData.Reduction.parameters base) :=
  recordPrograms (l.forReduction base (reductionInput base extra)) domain coef ch basis

theorem recordCharges_eval (l : FiniteLayout P s k) (c : CoefficientFields P s k) (w : Tensor P)
    (K : Fin n) (i : (s.mesh.cells K).resolved) (p : ℝ × ℝ) :
    let ch := (l.charges w).modeCharges K ((l.toLayout.mesh w).box K)
    ((recordSource l c).charges K i).eval (CellLeaf.scalarChargeArgs w p) =
      .cons (CellLeafBounds.charges (ch.curl i p) (ch.product i p) (ch.gradient i p) (ch.length i p)) .nil :=
  (l.charges w).modeFieldsAt_eval K ((l.toLayout.mesh w).box K) i (l.chargeCorners K)
    (l.toLayout.endpoints K) w p (projection_tuple _ _) (l.toLayout.endpoints_eq w K)

theorem recordLeafChecks (l : FiniteLayout P s k) (domain : Region P [Vec k])
    (c : CoefficientFields P s k) (ch : ChargeFields P) (b : BasisFields P n)
    (w : Tensor P) (passed : (recordPrograms l domain c ch b).Checked w)
    (q : Fin k → ℝ) (hq : domain.Mem w (.cons (CellLeafProgram.parameterTensor q) .nil))
    (K : Fin n) (coef : CellMesh.Key → ℝ × ℝ → ModeCoefficients)
    (hessian : ∀ (i : (s.mesh.cells K).resolved) p, p ∈ ((l.toLayout.mesh w).box K).rect →
      let t := ((c.hessian K i).eval (CellLeaf.scalarCoefficientArgs w (CellLeafProgram.parameterTensor q) p)).get .here
      t (vecCoord 0) = (coef i p).hess ∧ t (vecCoord 1) = (coef i p).curlHess)
    (lower : ∀ (i : (s.mesh.cells K).resolved) p, p ∈ ((l.toLayout.mesh w).box K).rect →
      (c.lower K i).eval (CellLeaf.scalarCoefficientArgs w (CellLeafProgram.parameterTensor q) p) =
      .cons (CellLeafBounds.triple (coef i p).curl (coef i p).strain (coef i p).velocity) .nil) :
    let box := (l.toLayout.mesh w).box K
    CellLeaf.Checks l.leaf w K box coef ((l.charges w).modeCharges K box) := by
  intro region
  let src := recordSource l c
  have same : CellLeafQuery.decodeBox (src.walls K) w = region := recordWalls_eq l w K
  have agree : CellLeaf.SourceAgreement l.leaf src w q K coef ((l.charges w).modeCharges K region) := by
    refine ⟨?_, ?_, fun i p _ => recordCharges_eval l c w K i p⟩
    · intro i p hp
      rw [same] at hp
      exact hessian i p hp
    · intro i p hp
      rw [same] at hp
      exact lower i p hp
  have result := CellLeaf.checks_of_pass l.leaf domain src w passed.leaf q hq K coef _ agree
  rwa [same] at result

end
end AlpogeBuckmaster.Translation.CellReduction
