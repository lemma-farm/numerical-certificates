import Translation.PairSurrogateActuator
import Auxiliary.ComplexCoordinates

namespace AlpogeBuckmaster.Translation.PairSurrogate

open NumericalCertificates RealNode ComplexNode FourierReference TensorMap
open Breakdown Breakdown.CertCell Breakdown.CoerciveWeak AssemblyGamma
open WeightEnclosure (flattenGrad)
open ComplexNode.CoordinateEvaluation
open private residualArgs from Certificate.PairSurrogate
open private secantResidual_mem from Translation.PairSurrogateActuator
noncomputable section

private theorem residualArgs_eval (v t : Fin 9 → ℂ) (b h curvature ε : ℝ) :
    residualArgs.eval (.cons (fun o => v (o 0)) (secantArguments t b h curvature ε)) =
      secantArguments (fun j => v j - (h : ℂ) * t j) b h curvature ε := by
  let tail : Tuple Tensor [R0,R0,R0,R0] := .cons (fun _ => b) (.cons (fun _ => h)
    (.cons (fun _ => curvature) (.cons (fun _ => ε) .nil)))
  change Tuple.cons (F := Tensor) (a := CVec 9)
    (fun o => ∑ k : Coord [9], ∑ l : Coord [9], ∑ _ : Coord [],
      (v (k 0) - (h : ℂ) * t (l 0)) * (gate (o 0) (axis k) : ℂ) *
        (gate (o 0) (axis l) : ℂ)) tail =
      .cons (fun o => v (o 0) - (h : ℂ) * t (o 0)) tail
  apply congrArg (fun out : Tensor (CVec 9) => Tuple.cons out tail)
  funext o
  simp only [sum_scalar, sum_gate_vec]
  rfl

variable {D : CellLayerData k C nE nM}

/-- Interpret a single query of the finite secant program. -/
theorem secantRow_mem_iff (s : Sampler D) (i : Fin k) (ι : Label) (p : ℝ × ℝ)
    (t : Fin 9 → ℂ) (b h curvature ε : ℝ)
    (point : TensorMap (P :: T) [s.payload i,R0,Vec 3,R0])
    (bound : TensorMap (P :: T) [CVec 9,R0,R0,R0,R0])
    (data : Tensor P) (x : Tuple Tensor T)
    (pointRead : point.eval (.cons data x) = incrementInputs (s.data i) 0 (planePoint p) h)
    (boundRead : bound.eval (.cons data x) = secantArguments t b h curvature ε) :
    (secantRow (s.velocity i ι) point bound).Mem data x ↔
      0 < h*(b+h*curvature)-Real.sqrt (cnormSq (fun j => s.secant i ι p h j - (h : ℂ) * t j))+ε := by
  let u (j : Fin 9) := s.secant i ι p h j - (h : ℂ) * t j
  have sample : (gradientIncrementMap (s.velocity i ι)).eval
      (incrementInputs (s.data i) 0 (planePoint p) h) =
        .cons (fun o => s.secant i ι p h (o 0)) .nil := by
    rw [gradientIncrementMap_eval _ _ _ _ _ _ (s.readVelocity i ι), s.secant_eq]
  have value : (((point.pipeMaps (gradientIncrementMap (s.velocity i ι))).pairMaps bound).pipeMaps
        residualArgs).eval (.cons data x) =
      secantArguments u b h curvature ε := by
    simp only [pipeMaps_eval, pairMaps_eval, pointRead, boundRead, sample]
    exact residualArgs_eval (s.secant i ι p h) t _ _ _ _
  rw [secantRow]
  exact secantAmplitudeCheck_mem _ _ _ u _ _ _ _ value


/-- A cumulative region on packed inputs can be checked directly. Its point
and profile maps are tied to the same sources used by the analytic limit. -/
theorem secantChecks_of_row (s : Sampler D) (A : Profiles D degree) (K : Fin D.mesh.count)
    (i : Fin k) (ι : Label) (E : Poly) {radius curvature : ℝ}
    (point : TensorMap (P :: T) [s.payload i,R0,Vec 3,R0])
    (bound : TensorMap (P :: T) [CVec 9,R0,R0,R0,R0])
    (data : Tensor P) (x : (ℝ × ℝ) → ℝ → ℝ → Tuple Tensor T)
    (pointRead : ∀ p h ε, point.eval (.cons data (x p h ε)) =
      incrementInputs (s.data i) 0 (planePoint p) h)
    (boundRead : ∀ p h ε, bound.eval (.cons data (x p h ε)) =
      secantArguments (flattenGrad (fun c => A.decode K (.inl i) ι p c.1 c.2)) ‖atPoint p E‖ h curvature ε)
    (check : ∀ p ∈ (D.mesh.box K).rect, ∀ h ∈ Set.Ioo (0 : ℝ) radius, ∀ ε > 0,
      (secantRow (s.velocity i ι) point bound).Mem data (x p h ε)) :
    SecantChecks s A K i ι E radius curvature := by
  intro p hp h hh ε he
  let t := flattenGrad (fun c => A.decode K (.inl i) ι p c.1 c.2)
  let u (j : Fin 9) := s.secant i ι p h j - (h : ℂ) * t j
  apply (secantResidual_mem u _ _ _ _).2
  exact (secantRow_mem_iff s i ι p t _ h curvature ε point bound data (x p h ε)
    (pointRead p h ε) (boundRead p h ε)).1 (check p hp h hh ε he)

end
end AlpogeBuckmaster.Translation.PairSurrogate
