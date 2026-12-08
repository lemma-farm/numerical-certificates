import Translation.CellReductionRecord
import Translation.CellCalculusRecordChecks

namespace AlpogeBuckmaster.Translation.CellReduction
open NumericalCertificates RealNode Breakdown.CertCell Breakdown.CertCell.CellCalculus
open Breakdown.CellCert.CellAnalysis
open CellCalculusRecord (FiniteLayout EntryChecks)
noncomputable section

variable {P : TensorTy} {n k : ℕ} {s : RowShift.Layout n}

private abbrev coefficient (D : CellLayerData k C e m) (q : Fin k → ℝ) :=
  ModeCoefficients.ofPieces (D.pieces q) (D.cert.period q) (D.bounds q) D.cert.weightFn D.azimuthOrder

/-- The common parameter region and coefficient evaluators agree with the
earlier instance decoder at the selected cell and mode. -/
structure ModeAgreement (l : FiniteLayout P s k) (domain : Region P [Vec k])
    (c : CoefficientFields P s k) (w : Tensor P) (D : CellLayerData k C e m) : Prop where
  admits : ∀ q ∈ D.cert.params, domain.Mem w (.cons (CellLeafProgram.parameterTensor q) .nil)
  hessian : ∀ q ∈ D.cert.params, ∀ K (i : (s.mesh.cells K).resolved) p,
    p ∈ ((l.toLayout.mesh w).box K).rect →
    let t := ((c.hessian K i).eval (CellLeaf.scalarCoefficientArgs w (CellLeafProgram.parameterTensor q) p)).get .here
    t (vecCoord 0) = (coefficient D q i p).hess ∧ t (vecCoord 1) = (coefficient D q i p).curlHess
  lower : ∀ q ∈ D.cert.params, ∀ K (i : (s.mesh.cells K).resolved) p,
    p ∈ ((l.toLayout.mesh w).box K).rect →
    let v := coefficient D q i p
    (c.lower K i).eval (CellLeaf.scalarCoefficientArgs w (CellLeafProgram.parameterTensor q) p) =
      .cons (CellLeafBounds.triple v.curl v.strain v.velocity) .nil

private theorem box_at {M N : CellMesh} (same : M = N) (K : Fin N.count) :
    M.box (K.cast (congrArg CellMesh.count same).symm) = N.box K := by
  subst M
  rfl

/-- Use the joined checks for the actual leaf and cell box in the decoded
record. The model fields refer to the earlier instance decoder. -/
theorem recordEntryChecks (l : FiniteLayout P s k) (domain : Region P [Vec k])
    (c : CoefficientFields P s k) (ch : ChargeFields P) (basis : BasisFields P n)
    (w : Tensor P) (passed : (recordPrograms l domain c ch basis).Checked w)
    (D : CellLayerData k C e m) (same : l.toLayout.mesh w = D.mesh)
    (mode : ModeAgreement l domain c w D)
    (errors : ∀ i, (l.modelErrors i).eval (.cons w .nil) =
      .cons (CellBoxReplay.errorVector (D.modelErrors (i.cast (congrArg CellMesh.count same)))) .nil)
    (facts : InstanceModel.ModelFacts (l.withCharges w D same))
    (signs : ∀ K, CellModelSplit.ErrorSigns (D.modelErrors K))
    (model : CellModelSplit.Checks (l.withCharges w D same)) : EntryChecks l w D same := by
  refine ⟨?_, passed.box, errors, facts, signs, model⟩
  intro Q K q hq
  let index : Fin n := K.cast (congrArg CellMesh.count same).symm
  have checked := recordLeafChecks l domain c ch basis w passed q (mode.admits q hq) index
    (coefficient D q) (mode.hessian q hq index) (mode.lower q hq index)
  have atBox : (l.toLayout.mesh w).box index = D.mesh.box K := box_at same K
  dsimp only at checked
  change CellLeaf.Checks l.leaf w index (D.mesh.box K) (coefficient D q)
    ((l.charges w).modeCharges index (D.mesh.box K))
  rwa [atBox] at checked

end
end AlpogeBuckmaster.Translation.CellReduction
