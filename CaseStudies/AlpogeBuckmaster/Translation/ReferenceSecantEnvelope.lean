import Certificate.ReferenceSecantEnvelope
import Translation.FourierReferenceSecant

namespace AlpogeBuckmaster.Translation.FourierReference

open NumericalCertificates RealNode ComplexNode WeightEnclosure Breakdown
open Breakdown.CellCert.GivenFields (ChartParams)
open private secantEnvelopeSource from Certificate.ReferenceSecantEnvelope
open private singleton_repr from Translation.OrbitEvaluationTensor
open TensorMap (pipeMaps_eval pairMaps_eval)
noncomputable section

set_option maxHeartbeats 800000

private theorem vectorCoord_eta (n : ℕ) (u : Coord [n]) : vecCoord (u 0) = u := by
  funext j
  exact Fin.cases rfl (fun k => Fin.elim0 k) j

def secantEnvelopeQuery (q : Tensor Q) (σ : ℝ) (y : Space) (h curvature ε : ℝ) :
    Tuple Tensor [Q,R0,Vec 3,R0,R0,R0] :=
  (incrementInputs q σ y h).append (.cons (a := R0) (fun _ => curvature) (.cons (a := R0) (fun _ => ε) .nil))

/-- A cumulative envelope row supplies the limiting derivative estimate once
its positive steps and slacks have been checked. -/
theorem secantChecks_of_envelope (m : TensorMap [Q,R0,Vec 3,R0] [CVec n])
    (length : Fin width) (b : ChartBoundLayout width)
    (query : TensorMap (P :: T) [Q,R0,Vec 3,R0,R0,R0]) (table : TensorMap (P :: T) [CVec width])
    (data : Tensor P) (q : Tensor Q) (weights : Tensor (CVec width)) (A : ChartParams)
    (hL : A.L0 = readReal weights length) (σ : ℝ) (y : Space) (radius curvature : ℝ)
    (xs : ℝ → ℝ → Tuple Tensor T)
    (readPoint : ∀ h ε, query.eval (.cons data (xs h ε)) = secantEnvelopeQuery q σ y h curvature ε)
    (readWeights : ∀ h ε, table.eval (.cons data (xs h ε)) = .cons weights .nil)
    (pass : ∀ h ∈ Set.Ioo 0 radius, ∀ ε > 0, (secantEnvelopeCheck m length b query table).Mem data (xs h ε)) :
    SecantChecks m q σ y radius ((decodeChartBound b weights).eval A y) curvature := by
  intro h hh ε he
  let r := m.eval (incrementInputs q σ y h)
  let u (i : Fin n) := r.get .here (vecCoord i)
  have input : (secantEnvelopeSource m query table).eval (.cons data (xs h ε)) =
      .cons weights (.cons (fun k => u (k 0)) (.cons (WeightEnclosure.vector y)
        (.cons (fun _ => h) (.cons (fun _ => curvature) (.cons (fun _ => ε) .nil))))) := by
    simp only [secantEnvelopeSource, pipeMaps_eval, pairMaps_eval, readPoint, readWeights]
    let tail : Tuple Tensor [Vec 3,R0,R0,R0] := .cons (WeightEnclosure.vector y) (.cons (fun _ => h)
      (.cons (fun _ => curvature) (.cons (fun _ => ε) .nil)))
    change (Tuple.cons weights .nil).append (r.append tail) = _
    have uval : r = .cons (fun k => u (k 0)) .nil := by
      have val : (fun k : Coord [n] => u (k 0)) = r.get .here := funext fun k => by
        exact congrArg (r.get .here) (vectorCoord_eta n k)
      erw [val]
      exact singleton_repr r
    rw [uval]
    rfl
  have val := chartSecantInputs_eval length b _ _ weights u y h curvature ε A input hL
  exact (secantAmplitudeCheck_mem _ data _ u _ h curvature ε val).1 (pass h hh ε he)

end
end AlpogeBuckmaster.Translation.FourierReference
