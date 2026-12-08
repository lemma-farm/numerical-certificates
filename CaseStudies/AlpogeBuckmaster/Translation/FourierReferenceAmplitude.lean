import Certificate.FourierReferenceAmplitude
import Translation.FourierReferenceCandidate
import Translation.WeightEnclosureChart

namespace AlpogeBuckmaster.Translation.FourierReference

open NumericalCertificates RealNode ComplexNode WeightEnclosure Breakdown
open Breakdown.CertCell Breakdown.CertCell.GivenShape Breakdown.CoerciveWeak
open Breakdown.CellCert.GivenFields (ChartParams)
open InstantiationCandidate (Layout)
open private amplitudeSource from Certificate.FourierReferenceAmplitude
noncomputable section

private theorem coord_eta (u : Coord [3]) : vecCoord (u 0) = u := by
  funext j
  exact Fin.cases rfl (fun k => Fin.elim0 k) j

private theorem coefficientTuple (v : Tuple Tensor [CVec 3]) (a : Fin 3 → ℂ)
    (h : ∀ i, v.get .here (vecCoord i) = a i) : v = .cons (fun u => a (u 0)) .nil := by
  cases v with
  | cons t tail =>
    cases tail
    congr 1
    funext u
    rw [← coord_eta u]
    exact h (u 0)

attribute [local irreducible] referenceVelocityMap ReferenceInstantiation.decodedData

set_option maxHeartbeats 1400000 in
/-- Passing the row is equivalent to the strict amplitude inequality with
its positive slack. The coefficient and envelope use the same physical point. -/
theorem referenceVelocityAmplitudeCheck_mem
    (agree : ∀ (c : ProfileField.Chart) (rs : List ProfileField.Member)
      (v : (ProfileField.certificate c rs).witness), ProfileField.AgreesWithPaper c rs v.val)
    (velocity : ∀ (c : ProfileField.Chart) (rs : List ProfileField.Member)
      (v : (ProfileField.certificate c rs).witness),
        let P := ProfileField.shapeParams c rs v.val
        let J := (ProfileField.givenJets c rs v.val).model
        VelocityFormula P J ∧ ConjugateKeys P J ∧ FlipKeys P J)
    (s : Layout n) (w : (ReferenceInstantiation.certificate s).witness) (reps : Finset (ℤ × ℤ))
    (D : CellLayerData s.base.base.rowShift.shift.chart.parameters C nE nM) (count : D.mesh.count = n)
    (ξ : Harmonic) (σ : ℝ) (y : Space) (ε : ℝ)
    (length : Fin width) (b : ChartBoundLayout width) (chart : ChartParams) (weights : Tensor (CVec width))
    (hL : chart.L0 = readReal weights length)
    (query : TensorMap (P :: T) [ReferenceInstantiation.Data s,R0,Vec 3,R0])
    (table : TensorMap (P :: T) [CVec width]) (data : Tensor P) (xs : Tuple Tensor T)
    (point : query.eval (.cons data xs) = .cons w.val
      (.cons (fun _ => σ) (.cons (vector y) (.cons (fun _ => ε) .nil))))
    (weightTable : table.eval (.cons data xs) = .cons weights .nil) :
    let d := ReferenceInstantiation.decodedData s w.val reps D count
    (referenceVelocityAmplitudeCheck s ξ length b query table).Mem data xs ↔
      0 < (decodeChartBound b weights).eval chart y - Coercive.velAmp d.given ξ σ y + ε := by
  intro d
  let V := modeVel ξ d.given σ y
  have coefficient : (referenceVelocityMap s ξ).eval (.cons w.val
      (.cons (fun _ => σ) (.cons (vector y) .nil))) = .cons (fun u => V (u 0)) .nil := by
    apply coefficientTuple
    exact referenceVelocityMap_modeVel agree velocity s w reps D count ξ σ y
  have src : (amplitudeSource s ξ query table).eval (.cons data xs) =
      .cons weights (.cons (fun u => V (u 0)) (.cons (vector y) (.cons (fun _ => ε) .nil))) := by
    simp only [amplitudeSource, TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval, point, weightTable]
    change (Tuple.cons weights .nil).append (((referenceVelocityMap s ξ).eval (.cons w.val
      (.cons (fun _ => σ) (.cons (vector y) .nil)))).append (.cons (vector y) (.cons (a := R0) (fun _ => ε) .nil))) = _
    rw [coefficient]
    rfl
  exact amplitudeCheck_mem 3 _ data xs V ((decodeChartBound b weights).eval chart y) ε
    (chartAmplitudeInputs_eval length b _ _ weights V y ε chart src hL)

end
end AlpogeBuckmaster.Translation.FourierReference
