import Translation.CellLeafProgramData
import Translation.CellLeafBounds

namespace AlpogeBuckmaster.Translation.CellLeafProgram
open NumericalCertificates RealNode ComplexNode Breakdown Breakdown.CertCell
open Breakdown.CertCell.CellCalculus Breakdown.CellCert.CellAnalysis
open CellLeafBounds (charges pointwise pointwiseInputs scalar zeroCoord)
open TensorMap (pipeMaps_eval pairMaps_eval)
noncomputable section
attribute [local irreducible] CellLeafBounds.pointwise CellLeafQuery.maskMargin

/-- The pointwise program reads the matrix, pair penalties and absorb values
from the same decoded leaf, with the charges evaluated at the same point. -/
theorem pointwiseArgs_eval (s : CellLeaf.Layout P n) (K : Fin n)
    (i : (s.mesh.cells K).resolved) (chargeMap : TensorMap (ChargeQuery P) [Vec 4])
    (walls : TensorMap [P] [Vec 4]) (w : Tensor P) (q : Fin k → ℝ) (p : ℝ × ℝ)
    (ch : ModeCharges) (S : Fin 3 → Fin 3 → ℂ) (V : Fin 3 → ℂ) (ε : ℝ)
    (agree : chargeMap.eval (.cons w (.cons (scalar p.1) (.cons (scalar p.2) .nil))) =
      .cons (charges (ch.curl i.val p) (ch.product i.val p) (ch.gradient i.val p) (ch.length i.val p)) .nil) :
    let B := CellLeafQuery.decodeBox walls w
    (pointwiseArgs k s K i chargeMap).eval (pointSource w q p (CellScalars.rHat B p) ε S V) =
      .cons (scalar p.1) (pointwiseInputs B (CellLeaf.decode s w K) ch i.val p S V ε) := by
  intro B
  have hCharges : chargeMap.eval (chargeArgs.eval (pointSource w q p (CellScalars.rHat B p) ε S V)) =
      .cons (charges (ch.curl i.val p) (ch.product i.val p) (ch.gradient i.val p) (ch.length i.val p)) .nil :=
    agree
  simp only [pointwiseArgs, pipeMaps_eval, pairMaps_eval, matrixAt_eval, pairPenalty_eval, absorb_eval, hCharges]
  rfl

private theorem scalar_tuple (t : Tuple Tensor [R0]) :
    t = .cons (scalar (t.get .here zeroCoord)) .nil := by
  cases t with | cons out tail =>
  cases tail
  congr 1
  funext o
  apply congrArg out
  funext i
  exact Fin.elim0 i

/-- The mask preserves the full pointwise residual at any nonzero radius. -/
theorem maskedPointwise_eval (B : CellBox) (T : LeafValues) (ch : ModeCharges) (i : ℤ × ℤ)
    (p : ℝ × ℝ) (S : Fin 3 → Fin 3 → ℂ) (V : Fin 3 → ℂ) (ε : ℝ) (offAxis : p.1 ≠ 0) :
    maskedPointwise.eval (.cons (scalar p.1) (pointwiseInputs B T ch i p S V ε)) =
      pointwise.eval (pointwiseInputs B T ch i p S V ε) := by
  unfold maskedPointwise
  simp only [pipeMaps_eval, pairMaps_eval]
  let t := pointwise.eval (pointwiseInputs B T ch i p S V ε)
  change CellLeafQuery.maskMargin.eval ((Tuple.cons (F := Tensor) (a := R0) (scalar p.1) t).append (.cons (scalar ε) .nil)) = t
  rw [scalar_tuple t]
  exact (CellLeafQuery.maskMargin_eval p.1 _ ε).trans (by rw [ite_eq_right offAxis])

attribute [local irreducible] maskedPointwise pointwiseArgs sources

/-- A checked pointwise program gives positive paper residuals with arbitrary
complex test fields at each point of the decoded cell off the axis. -/
theorem pointwise_positive_of_pass (s : CellLeaf.Layout P n) (K : Fin n)
    (i : (s.mesh.cells K).resolved) (walls : TensorMap [P] [Vec 4])
    (domain : Region P [Vec k]) (chargeMap : TensorMap (ChargeQuery P) [Vec 4]) (w : Tensor P)
    (pass : ∀ xs, (pointwiseCertificate s K i walls domain chargeMap).premise.Mem w xs →
      (pointwiseCertificate s K i walls domain chargeMap).conclusion.Mem w xs)
    (q : Fin k → ℝ) (hq : domain.Mem w (.cons (parameterTensor q) .nil))
    (p : ℝ × ℝ) (hp : p ∈ (CellLeafQuery.decodeBox walls w).rect) (offAxis : p.1 ≠ 0)
    (ch : ModeCharges)
    (agree : chargeMap.eval (.cons w (.cons (scalar p.1) (.cons (scalar p.2) .nil))) =
      .cons (charges (ch.curl i.val p) (ch.product i.val p) (ch.gradient i.val p) (ch.length i.val p)) .nil)
    (S : Fin 3 → Fin 3 → ℂ) (V : Fin 3 → ℂ) (ε : ℝ) (hε : 0 < ε) :
    0 < (pointwise.eval (pointwiseInputs (CellLeafQuery.decodeBox walls w)
      (CellLeaf.decode s w K) ch i.val p S V ε)).get .here zeroCoord := by
  obtain ⟨u,v,huv⟩ := CellLeafQuery.exists_point (CellLeafQuery.decodeBox walls w) hp
  have admitted : (pointwiseCertificate s K i walls domain chargeMap).premise.Mem w
      (sourceTests q u v ε S V) := by
    change (premise domain).Mem w (sourceTests q u v ε S V)
    exact (premise_iff domain w q u v ε S V).mpr ⟨hq,hε⟩
  have h := pass (sourceTests q u v ε S V) admitted
  change allPositive [[]] ((((sources walls).pipeMaps (pointwiseArgs k s K i chargeMap)).pipeMaps
    maskedPointwise).eval (.cons w (sourceTests q u v ε S V))) at h
  rw [pipeMaps_eval, pipeMaps_eval, sources_eval walls w q u v ε S V, huv,
    pointwiseArgs_eval s K i chargeMap walls w q p ch S V ε agree,
    maskedPointwise_eval _ _ _ _ _ _ _ _ offAxis] at h
  let t := pointwise.eval (pointwiseInputs (CellLeafQuery.decodeBox walls w)
    (CellLeaf.decode s w K) ch i.val p S V ε)
  change allPositive [[]] t at h
  rw [scalar_tuple t] at h
  exact h.1 zeroCoord

/-- Remove the positive slack to get the paper's pointwise inequality. -/
theorem pointwise_of_pass (s : CellLeaf.Layout P n) (K : Fin n)
    (i : (s.mesh.cells K).resolved) (walls : TensorMap [P] [Vec 4])
    (domain : Region P [Vec k]) (chargeMap : TensorMap (ChargeQuery P) [Vec 4]) (w : Tensor P)
    (pass : ∀ xs, (pointwiseCertificate s K i walls domain chargeMap).premise.Mem w xs →
      (pointwiseCertificate s K i walls domain chargeMap).conclusion.Mem w xs)
    (q : Fin k → ℝ) (hq : domain.Mem w (.cons (parameterTensor q) .nil))
    (p : ℝ × ℝ) (hp : p ∈ (CellLeafQuery.decodeBox walls w).rect) (offAxis : p.1 ≠ 0)
    (ch : ModeCharges)
    (agree : chargeMap.eval (.cons w (.cons (scalar p.1) (.cons (scalar p.2) .nil))) =
      .cons (charges (ch.curl i.val p) (ch.product i.val p) (ch.gradient i.val p) (ch.length i.val p)) .nil)
    (S : Fin 3 → Fin 3 → ℂ) (V : Fin 3 → ℂ) :
    let T := CellLeaf.decode s w K
    0 ≤ CellScalars.rHat (CellLeafQuery.decodeBox walls w) p *
      (sesqValue (T.localMatrix i.val p) (pairVec S V) -
        supremumLoss (ch.curl i.val p) (ch.product i.val p) (ch.gradient i.val p) (ch.length i.val p) S V -
        T.boxPairPenalty i.val S V) + T.absorbValue i.val S V := by
  apply (CellLeafBounds.pointwise_iff (CellLeafQuery.decodeBox walls w) (CellLeaf.decode s w K) ch i.val p S V).mp
  intro ε hε
  exact pointwise_positive_of_pass s K i walls domain chargeMap w pass q hq p hp offAxis ch agree S V ε hε

end
end AlpogeBuckmaster.Translation.CellLeafProgram
