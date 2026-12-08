import Certificate.AdjointEnclosure
import Translation.AdjointCandidate
import Translation.AppendBlock
import Auxiliary.AdjointBounds

namespace AlpogeBuckmaster.Translation.AdjointEnclosure
open NumericalCertificates RealNode Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape
open CertReduction
open private candidateInput pointInputs from Certificate.AdjointEnclosure
open private one baseArgs_eval from Translation.AppendBlock
open private shiftInput_eval from Translation.CellConstants
noncomputable section

def baseData (s : Layout n) (w : Tensor (Data s)) : Tensor (AdjointCandidate.Data s.base) :=
  AppendBlock.baseData (blockWidth s) w

def blockData (s : Layout n) (w : Tensor (Data s)) : Tensor (Block s) :=
  AppendBlock.blockData (headWidth s) w

def shiftTable (s : Layout n) (w : Tensor (Data s)) : Tensor (ShiftEnclosure.Data (shift s)) :=
  RowActuators.shiftTable s.base.base (ShapeCandidate.baseData s.base.base (AdjointCandidate.baseData s.base (baseData s w)))

def sizes (s : Layout n) (w : Tensor (Data s)) : Tensor (Vec (count s)) :=
  (ShiftEnclosure.slice (.here : Slot [Block s] _) 0).eval (.cons (blockData s w) .nil)

def adjointQuad (s : Layout n) (w : Tensor (Data s)) : Tensor (Vec (count s)) :=
  (ShiftEnclosure.slice (.here : Slot [Block s] _) (count s)).eval (.cons (blockData s w) .nil)

def adjointL2 (s : Layout n) (w : Tensor (Data s)) : Tensor (Vec (count s)) :=
  (ShiftEnclosure.slice (.here : Slot [Block s] _) (2 * count s)).eval (.cons (blockData s w) .nil)

def quadraticNumbers (s : Layout n) (w : Tensor (Data s)) : AdjointQuadNumbers (count s) :=
  ⟨s.cubic, fun i => sizes s w (vecCoord i)⟩

/-- Install the quadratic bounds from the suffix in the data whose adjoint
field still comes from the original common prefix. -/
def decodedData (s : Layout n) (w : Tensor (Data s)) (reps : Finset (ℤ × ℤ))
    (D : CellLayerData (count s) C nE nM) (countEq : D.mesh.count = n) (F : GivenShapeEntry (count s)) :
    CellLayerData (count s) C nE nM :=
  let d := AdjointCandidate.decodedData s.base (baseData s w) reps D countEq F
  {d with cert := {d.cert with
    adjointQuad := fun i => adjointQuad s w (vecCoord i)
    adjointL2 := fun i => adjointL2 s w (vecCoord i)}}

def testArgs (s : Layout n) (ε σ : ℝ) (y : Space) : Tuple Tensor (Tests s) :=
  .cons (fun _ => ε) (.cons (fun _ => 0) (.cons (fun _ => 0) (.cons (fun _ => 0)
    (.cons (fun _ => 0) (.cons (fun _ => σ) (.cons (ShiftEnclosure.vectorTensor y) (.cons (fun _ => 0) .nil)))))))

def sampled (s : Layout n) (w : Tensor (Data s)) (ε σ : ℝ) (y : Space) : Tuple Tensor (Sample s) :=
  .cons (AdjointCandidate.adjointData s.base (baseData s w)) (.cons (shiftTable s w)
    (.cons (blockData s w) (.cons (fun _ => ε) (.cons (fun _ => σ) (.cons (ShiftEnclosure.vectorTensor y) .nil)))))

private theorem projections_eval (s : Layout n) (w : Tensor (AdjointCandidate.Data s.base)) :
    (projections s).eval (.cons w .nil) = .cons (AdjointCandidate.adjointData s.base w)
      (.cons (RowActuators.shiftTable s.base.base
        (ShapeCandidate.baseData s.base.base (AdjointCandidate.baseData s.base w))) .nil) := by
  rw [projections, TensorMap.pairMaps_eval, TensorMap.pipeMaps_eval]
  rw [one ((AdjointCandidate.baseInput s.base).eval (.cons w .nil)), shiftInput_eval]
  rfl

private theorem candidateInput_eval (s : Layout n) (w : Tensor (Data s)) (ε σ : ℝ) (y : Space) :
    (candidateInput s).eval (.cons w (testArgs s ε σ y)) = .cons w .nil := rfl

private theorem pointInputs_eval (s : Layout n) (w : Tensor (Data s)) (ε σ : ℝ) (y : Space) :
    (pointInputs s).eval (.cons w (testArgs s ε σ y)) =
      .cons (fun _ => ε) (.cons (fun _ => σ) (.cons (ShiftEnclosure.vectorTensor y) .nil)) := rfl

theorem sample_eval (s : Layout n) (w : Tensor (Data s)) (ε σ : ℝ) (y : Space) :
    (sample s).eval (.cons w (testArgs s ε σ y)) = sampled s w ε σ y := by
  simp only [sample, TensorMap.pairMaps_eval, TensorMap.pipeMaps_eval, candidateInput_eval, pointInputs_eval]
  rw [one ((AppendBlock.prefixMap (headWidth s) (blockWidth s)).eval (.cons w .nil)),
    one ((AppendBlock.suffixMap (headWidth s) (blockWidth s)).eval (.cons w .nil)), projections_eval]
  rfl

attribute [local irreducible] Region.Mem

/-- The original adjoint certificate retains every test on its prefix. -/
def baseWitness (s : Layout n) (w : (certificate s).witness) : (AdjointCandidate.certificate s.base).witness := by
  refine ⟨baseData s w.val, ?_⟩
  intro xs hp
  cases xs with | cons ε tail =>
  have p : (certificate s).premise.Mem w.val (.cons ε tail) := by
    unfold Region.Mem at hp ⊢
    exact hp
  have pass := w.property _ p
  simp only [certificate,Region.inter_mem] at pass
  have basePass := pass.1
  unfold Region.Mem at basePass ⊢
  let r := (AdjointCandidate.certificate s.base).conclusion
  let args := AppendBlock.baseArgs (headWidth s) (blockWidth s) (Tests s)
  let xs := Tuple.cons ε tail
  have eval : ((args.pipeMaps r.residuals).eval (.cons w.val xs)) = r.residuals.eval (.cons (baseData s w.val) xs) :=
    (TensorMap.pipeMaps_eval args r.residuals _).trans (congrArg r.residuals.eval (baseArgs_eval w.val xs))
  exact eval ▸ basePass

end
end AlpogeBuckmaster.Translation.AdjointEnclosure
