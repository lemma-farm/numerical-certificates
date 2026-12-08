import Translation.ExteriorChargeValues
import Translation.ModeCover
import Auxiliary.CellRows
import Auxiliary.ComplexCoordinates

namespace AlpogeBuckmaster.Translation.ExteriorCoverData

open NumericalCertificates RealNode ComplexNode Breakdown.CertCell Breakdown.CertCell.TailBand Assembly
open ModeCover
open ComplexNode.CoordinateEvaluation (sum_scalar)
open private stretchKernel planeSlack planeArgs planeWitness keepSlack from Certificate.ExteriorCoverData
open private entryEnv from Translation.ModeCover
open private penaltiesAt from Translation.ExteriorChargeValues

noncomputable section

theorem readReal_eval (w : Tensor (CVec width)) (slot : Fin width) :
    (readReal slot).eval (.cons w .nil) = .cons (fun _ => realAt w slot) .nil := by
  apply congrArg (fun f : Tensor R0 => (.cons f .nil : Tuple Tensor [R0]))
  funext o
  exact CellRows.endpoint_eval .here (.cons w .nil) slot o

private theorem scalar_eta (f : Tensor R0) : f = fun _ => f FarField.scalarCoord := by
  funext t
  congr 1
  funext i
  exact Fin.elim0 i

private theorem penalties_eval (s : FarField.Layout width n c e m) (a : ChargeLayout width)
    (w : Tensor (CVec width)) (p : Plane) :
    a.penalties.eval (FarField.planeInput w p) = scalarArgs
      [(decodeCharges s a w).curlCharge p, (decodeCharges s a w).gradCharge p,
        (decodeCharges s a w).velCharge p] := by
  let q := a.penalties.eval (FarField.planeInput w p)
  change q = scalarArgs [q.get .here FarField.scalarCoord, q.get (.next .here) FarField.scalarCoord,
    q.get (.next (.next .here)) FarField.scalarCoord]
  cases q with | cons u q =>
  cases q with | cons v q =>
  cases q with | cons x q =>
  cases q
  change (.cons u (.cons v (.cons x .nil)) : Tuple Tensor [R0,R0,R0]) =
    .cons (fun _ => u FarField.scalarCoord) (.cons (fun _ => v FarField.scalarCoord)
      (.cons (fun _ => x FarField.scalarCoord) .nil))
  exact congrArg₂ Tuple.cons (scalar_eta u)
    (congrArg₂ Tuple.cons (scalar_eta v) (congrArg (fun t => Tuple.cons t .nil) (scalar_eta x)))

theorem modeValues_eval (s : FarField.Layout width n c e m) (w : Tensor (CVec width))
    (ι : ℤ × ℤ) (p : Plane) :
    (modeValues s).eval (FarField.planeInput w p) = scalarArgs
      [(FarField.exteriorCharges s w).curl ι p, (FarField.exteriorCharges s w).product ι p,
        (FarField.exteriorCharges s w).gradient ι p, (FarField.exteriorCharges s w).length ι p] := by
  have h := FarField.exteriorCharges_eval s w ι p
  unfold FarField.exteriorChargesMap at h
  rw [TensorMap.pipeMaps_eval] at h
  exact h

theorem entryValues_eval (s : FarField.Layout width n c e m) (a : ChargeLayout width)
    (w : Tensor (CVec width)) (p : Plane) :
    let ec := decodeCharges s a w
    (entryValues s a).eval (FarField.planeInput w p) =
      scalarArgs [ec.stretchConst,ec.strain p,ec.meanGrad p,ec.waveGrad p,ec.length p,
        ec.curlCharge p,ec.gradCharge p,ec.velCharge p] := by
  intro ec
  rw [entryValues, TensorMap.pairMaps_eval, TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval]
  change ((readReal a.stretch).eval (.cons w .nil)).append
    (((modeValues s).eval (FarField.planeInput w p)).append
      (a.penalties.eval (FarField.planeInput w p))) = _
  rw [readReal_eval, modeValues_eval s w (0,0), penalties_eval s a w p]
  rfl

theorem exterior_mem (s : FarField.Layout width n c e m) (w : Tensor (CVec width))
    (ε : ℝ) (p : Plane) :
    (exterior s).Mem w (FarField.planeTests ε p) ↔ 0 < ε ∧ p ∈ (FarField.meshOf s w).exterior ∩ halfPlane := by
  unfold exterior Region.Mem
  rw [TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval, TensorMap.pipeMaps_eval]
  change allPositive (FarField.exteriorDomain n).shapes ((FarField.exteriorDomain n).residuals.eval
    ((s.walls.eval (.cons w .nil)).append (FarField.planeTests ε p))) ↔ _
  rw [FarField.singleton_eq (s.walls.eval _)]
  exact FarField.exteriorDomain_mem s.mesh (FarField.wallTable s w) ε p

private theorem scalar_slack (w : Tensor W) (ε : ℝ) :
    (slackRegion W).Mem w (scalarArgs [ε]) ↔ 0 < ε :=
  (args_positive [ε]).trans (by simp)

private theorem plane_slack (w : Tensor W) (ε : ℝ) (p : Plane) :
    (planeSlack W).Mem w (FarField.planeTests ε p) ↔ 0 < ε :=
  (args_positive [ε]).trans (by simp)

private theorem stretchArgs_eval (a : ChargeLayout width) (w : Tensor (CVec width)) (ε : ℝ) :
    (stretchArgs a).eval (.cons w (scalarArgs [ε])) = scalarArgs [realAt w a.stretch,ε] := by
  rw [stretchArgs, TensorMap.pairMaps_eval, TensorMap.pipeMaps_eval]
  change ((readReal a.stretch).eval (.cons w .nil)).append (scalarArgs [ε]) = _
  rw [readReal_eval]
  rfl

theorem stretchKernel_eval (x ε : ℝ) :
    stretchKernel.eval (scalarArgs [x,ε]) = scalarArgs [ε+(x-Real.sqrt (7/2))] := by
  have h : (∑ _ : Coord [], ∑ _ : Coord [], (ε+(x-Real.sqrt (7/2)))) = ε+(x-Real.sqrt (7/2)) := by
    rw [sum_scalar,sum_scalar]
  exact congrArg (fun x : ℝ => (Tuple.cons (fun _ => x) .nil : Tuple Tensor [R0])) h

private theorem penaltyArgs_eval (s : FarField.Layout width n c e m) (a : ChargeLayout width)
    (w : Tensor (CVec width)) (ε : ℝ) (p : Plane) :
    (penaltyArgs a).eval (.cons w (FarField.planeTests ε p)) =
      chargeSignsAndBoundsArgs (realAt w a.cap) (decodeCharges s a w) p ε := by
  simp only [penaltyArgs, TensorMap.pairMaps_eval, TensorMap.pipeMaps_eval]
  change ((readReal a.cap).eval (.cons w .nil)).append
    ((a.penalties.eval (FarField.planeInput w p)).append
      (((readReal a.stretch).eval (.cons w .nil)).append (scalarArgs [ε]))) = _
  rw [readReal_eval, readReal_eval, penalties_eval s a w p]
  rfl

private theorem modeBoundArgs_eval (s : FarField.Layout width n c e m) (a : ChargeLayout width)
    (w : Tensor (CVec width)) (ι : ℤ × ℤ) (ε : ℝ) (p : Plane) :
    (modeBoundArgs s a).eval (.cons w (FarField.planeTests ε p)) =
      chargeBoundsArgs (realAt w a.cap) (FarField.exteriorCharges s w) ι p ε := by
  simp only [modeBoundArgs, TensorMap.pairMaps_eval, TensorMap.pipeMaps_eval]
  change ((readReal a.cap).eval (.cons w .nil)).append
    (((modeValues s).eval (FarField.planeInput w p)).append (scalarArgs [ε])) = _
  rw [readReal_eval, modeValues_eval s w ι p]
  rfl

abbrev Passes (c : Certificate P Q) (w : Tensor P) :=
  ∀ xs, c.premise.Mem w xs → c.conclusion.Mem w xs

structure ChargePasses (s : FarField.Layout width n c e m) (a : ChargeLayout width)
    (w : Tensor (CVec width)) : Prop where
  stretch : Passes (stretchCertificate a) w
  penalties : Passes (penaltyCertificate a) w
  bounds : Passes (modeBoundCertificate s a) w

theorem stretch_le_of_checks (s : FarField.Layout width n c e m) (a : ChargeLayout width)
    (w : Tensor (CVec width)) (h : ChargePasses s a w) :
    Real.sqrt (7 / 2) ≤ (decodeCharges s a w).stretchConst := by
  change Real.sqrt (7/2) ≤ realAt w a.stretch
  apply sub_nonneg.mp
  apply (nonnegative_iff_positive_slack _).2
  intro ε he
  have pos := checked_positive (shapes := [[]]) (slackRegion _) (stretchArgs a) stretchKernel ⟨w,h.stretch⟩
    (scalarArgs [ε]) ((scalar_slack w ε).2 he)
  change allPositive [[]] (stretchKernel.eval ((stretchArgs a).eval (.cons w (scalarArgs [ε])))) at pos
  rw [stretchArgs_eval, stretchKernel_eval] at pos
  rw [add_comm]
  exact pos.1 FarField.scalarCoord

private theorem stretch_nonneg (s : FarField.Layout width n c e m) (a : ChargeLayout width)
    (w : Tensor (CVec width)) (h : ChargePasses s a w) : 0 ≤ (decodeCharges s a w).stretchConst :=
  (Real.sqrt_nonneg _).trans (stretch_le_of_checks s a w h)


theorem covers_of_passes (s : FarField.Layout width n c e m) (a : ChargeLayout width)
    (w : Tensor (CVec width)) (Z : Set Plane) (I : Set (ℤ × ℤ))
    (length : ∀ p ∈ Z, 0 < (FarField.exteriorCharges s w).length (0,0) p)
    (h : ChargePasses s a w) :
    (decodeCharges s a w).Covers (FarField.exteriorCharges s w) I Z := by
  refine ⟨stretch_nonneg s a w h,?_⟩
  intro ι hi p hp
  exact ⟨le_rfl,le_rfl,le_rfl,rfl,length p hp⟩

theorem penalty_of_passes (s : FarField.Layout width n c e m) (a : ChargeLayout width)
    (w : Tensor (CVec width)) (h : ChargePasses s a w) (p : Plane) :
    let ec := decodeCharges s a w
    let cap := realAt w a.cap
    (0 ≤ ec.curlCharge p ∧ 0 ≤ ec.gradCharge p ∧ 0 ≤ ec.velCharge p) ∧
      |ec.curlCharge p| ≤ cap ∧ |ec.gradCharge p| ≤ cap ∧ |ec.velCharge p| ≤ cap ∧
      |ec.stretchConst| ≤ cap := by
  intro ec cap
  apply (chargeSignsAndBounds_iff cap ec p).1
  intro ε he
  have pos := checked_positive (shapes := [[],[],[],[],[],[],[]]) (planeSlack _) (penaltyArgs a)
    chargeSignsAndBounds ⟨w,h.penalties⟩ (FarField.planeTests ε p) ((plane_slack w ε p).2 he)
  rw [penaltyArgs_eval s a w ε p] at pos
  exact pos


def projection (s : FarField.Layout width n c e m) (a : ChargeLayout width)
    (w : Tensor (CVec width)) :
    ExteriorChargeProjection w (decodeCharges s a w) (FarField.exteriorCharges s w) where
  entryMap := a.penalties
  entry_eq p := penalties_eval s a w p
  modeMap := FarField.exteriorChargesMap s
  mode_eq ι p := FarField.exteriorCharges_eval s w ι p

end
end AlpogeBuckmaster.Translation.ExteriorCoverData
