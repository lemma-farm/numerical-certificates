import Certificate.CoefficientCoverPrograms
import Translation.CoefficientEnclosureAggregate
import Translation.CoefficientQueries
import Auxiliary.CoefficientEnclosureChecks

namespace AlpogeBuckmaster.Translation.CoefficientEnclosure
open NumericalCertificates RealNode ComplexNode InstanceData ModeCover
open WeightEnclosure.Cumulative
open TensorMap (pipeMaps_eval pairMaps_eval)
noncomputable section

def coverEnv (parent : Tensor P) (seed : Tensor (Vec k)) (ε : ℝ) (p : ℝ × ℝ) :
    Tuple Tensor (CoverInputs P k) :=
  .cons parent (.cons seed (FarField.planeTests ε p))

theorem coefficientParent_eval (s : Reduction.Layout n width c e m)
    (project : TensorMap [P] [Reduction.Data s])
    (parent : Tensor P) (w : Tensor (Reduction.Data s)) (seed : Tensor (Vec (Parameters s)))
    (ε : ℝ) (p : ℝ × ℝ) (hProject : project.eval (.cons parent .nil) = .cons w .nil) :
    (coefficientParent s project).eval (coverEnv parent seed ε p) = coefficientEnv s w seed ε p := by
  unfold coefficientParent
  rw [pairMaps_eval,pipeMaps_eval]
  change (project.eval (.cons parent .nil)).append
    (.cons seed (FarField.planeTests ε p)) = _
  rw [hProject]
  rfl

theorem tablePoint_eval (k : ℕ) (tables : TensorMap [P] [CVec width])
    (parent : Tensor P) (table : Tensor (CVec width)) (seed : Tensor (Vec k))
    (ε : ℝ) (p : ℝ × ℝ) (hTables : tables.eval (.cons parent .nil) = .cons table .nil) :
    (tablePoint k tables).eval (coverEnv parent seed ε p) =
      .cons table (scalarArgs [p.1,p.2]) := by
  unfold tablePoint
  rw [pairMaps_eval,pipeMaps_eval]
  change (tables.eval (.cons parent .nil)).append (scalarArgs [p.1,p.2]) = _
  rw [hTables]
  rfl

theorem coverFloorValues_eval (k : ℕ) (floor : TensorMap [P] [R0])
    (sample : TensorMap (CoverInputs P k) CoefficientOutputs) (w : Tensor P)
    (seed : Tensor (Vec k)) (ε : ℝ) (p : ℝ × ℝ)
    (f : ℝ) (a : Breakdown.CertCell.ModeCoefficients)
    (hf : floor.eval (.cons w .nil) = scalarArgs [f])
    (ha : sample.eval (coverEnv w seed ε p) = coefficientOutputs a) :
    (coverFloorValues k floor sample).eval (coverEnv w seed ε p) = floorArgs a p f ε := by
  unfold coverFloorValues
  simp only [pairMaps_eval,pipeMaps_eval,ha]
  change (floor.eval (.cons w .nil)).append
    ((coefficientOutputs a).append (scalarArgs [p.1,p.2,ε])) = _
  rw [hf]
  rfl

theorem coverResolvedValues_eval (k : ℕ) (lower : TensorMap [P] CoefficientOutputs)
    (sample : TensorMap (CoverInputs P k) CoefficientOutputs) (w : Tensor P)
    (seed : Tensor (Vec k)) (ε : ℝ) (p : ℝ × ℝ)
    (l a : Breakdown.CertCell.ModeCoefficients)
    (hl : lower.eval (.cons w .nil) = coefficientOutputs l)
    (ha : sample.eval (coverEnv w seed ε p) = coefficientOutputs a) :
    (coverResolvedValues k lower sample).eval (coverEnv w seed ε p) = resolvedArgs l a ε := by
  unfold coverResolvedValues
  simp only [pairMaps_eval,pipeMaps_eval,ha]
  change (lower.eval (.cons w .nil)).append
    ((coefficientOutputs a).append (scalarArgs [ε])) = _
  rw [hl]
  rfl

end
end AlpogeBuckmaster.Translation.CoefficientEnclosure
