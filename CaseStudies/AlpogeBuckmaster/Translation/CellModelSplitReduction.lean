import Translation.CellModelSplitModelEval
import Translation.CellModelSplitReductionBase
import Translation.InstanceDataReductionEval

namespace AlpogeBuckmaster.Translation.CellModelSplit
open NumericalCertificates Breakdown Breakdown.CertCell CellCalculus Breakdown.CellLayerSystem DefectFields
open InstanceData.Reduction
open Breakdown.CertCell.GivenShape (knotZeroHess)
noncomputable section

/-- All tests query the wall, model and reference blocks of the same cumulative
reduction. The exact reference jets are supplied independently. -/
def ReductionTests (s : Layout n width c nE nM) (w : Tensor (Data s))
    (reps : Finset (ℤ × ℤ)) (D : CellLayerData (parameters s) (Fin c) nE nM) (count : D.mesh.count = n)
    (B : ReductionEntries (parameters s)) (J : ℝ → Space → Tensor J3) (H : ℝ → Space → Tensor H3) : Prop :=
  let r := ReductionAdjoint.reductionData s.base (root s w)
  let a := s.base.base.base
  EvaluatedChecks (decodedData s w reps D count B) s.model (polynomialData s w) (wallData s w)
    (rowLayout s).rowShift.shift (InstantiationCandidate.shiftTable a (ReductionCandidate.core a r)) J H

/-- The masked Hessian is installed from the same decoded reference shape. -/
theorem reduction_givenHess (s : Layout n width c nE nM) (w : Tensor (Data s))
    (reps : Finset (ℤ × ℤ)) (D : CellLayerData (parameters s) (Fin c) nE nM) (count : D.mesh.count = n)
    (B : ReductionEntries (parameters s)) :
    let r := ReductionAdjoint.reductionData s.base (root s w)
    let a := s.base.base.base
    let f := ReferenceInstantiation.shape a (ReductionCandidate.reference a r)
    (decodedData s w reps D count B).givenHess = knotZeroHess f.params f.model := rfl

set_option maxHeartbeats 1400000 in
/-- A common reduction witness supplies the model structure and error table for
the paper's cell split. The physical tests bound its full residual with zero tails. -/
theorem of_reduction_witness (s : Layout n width c nE nM) (w : (certificate s).witness)
    (reps : Finset (ℤ × ℤ)) (D : CellLayerData (parameters s) (Fin c) nE nM) (count : D.mesh.count = n)
    (B : ReductionEntries (parameters s)) (J : ℝ → Space → Tensor J3) (H : ℝ → Space → Tensor H3)
    (first : FirstJetMatches (decodedData s w.val reps D count B) J)
    (second : SecondJetMatches (decodedData s w.val reps D count B) H)
    (pass : ReductionTests s w.val reps D count B J H) (cut : Fin n → ℕ) :
    let d := decodedData s w.val reps D count B
    ∀ K, IsCellModelSplit d.mesh.box d.azimuthOrder K (d.mesh.maxVolumeDeg K) d.given d.givenHess
      d.model (d.modelErrors K) zeroHigh (zeroLong (cut K)) := by
  intro d
  let r := ReductionAdjoint.reductionData s.base (root s w.val)
  let a := s.base.base.base
  let t := (rowLayout s).rowShift.shift
  let ref := InstantiationCandidate.shiftTable a (ReductionCandidate.core a r)
  have given : d.given = ShiftEnclosure.referenceAt t ref := rfl
  have checks : Checks d := checks_of_model_eval d s.model (polynomialData s w.val) (wallData s w.val)
    t ref J H given (fun K σ y hy => InstanceData.Reduction.cellEvaluate_ownSolid s w.val reps D count B K σ y hy)
    first second pass
  exact of_reduction_checks s w reps D count B checks cut

end
end AlpogeBuckmaster.Translation.CellModelSplit
