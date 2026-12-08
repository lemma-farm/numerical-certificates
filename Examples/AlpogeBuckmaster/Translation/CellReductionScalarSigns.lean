import Translation.CellReductionScalarChecks

namespace AlpogeBuckmaster.Translation.CellReduction
open NumericalCertificates RealNode
open InstanceData.Reduction (Layout parameters)
open InstanceData.Reduction.Native (Sources)
open private scalarCoord from Translation.AdjointInclusionCandidate
open private capSign signRegion signRegions inclusionBase from Translation.CellReductionScalarChecks
open private withVars scalarSlot from NumericalCertificates.DSL
open private sumPositions lookup from NumericalCertificates.Real
noncomputable section
set_option hygiene false
set_option maxHeartbeats 650000
attribute [local irreducible] withScalarChecks withOffset withEnclosure
  InstanceScalars.certificate InstanceData.Reduction.certificate ReductionAdjoint.certificate
  LinkedPotentials.certificate RowFamily.certificate CellMesh.certificate

section
variable {n width c e m degree terms : ℕ}
variable (s : Layout n width c e m) (extra : ℕ)
local notation "P" => Data s extra
variable (blocks : ScalarTail.Blocks s P degree terms)
  (a : Programs P n (parameters s)) (reps : Finset (ℤ × ℤ)) (secants : SecantTable s.weights.bounds.labels)
  (src : Sources s P) (shells : ℕ) (offset : TensorMap [P] [Vec (OffsetEnclosure.blockWidth (parameters s) shells)])
  (w : (withScalarChecks s extra blocks a reps secants src shells offset).witness)

local notation "pairing" => ScalarTail.actuatorPairingInput s (instanceInput s extra) blocks
local notation "source" => scalarSources s extra blocks src

/-- Inclusion is verified on the native data and the pairing caps from this very parent. -/
theorem scalarInclusion_of_witness :
    let d := (InstanceData.Reduction.Native.decodePacked s source shells offset w.val reps).cert
    let cap := ReductionActuatorPairing.cap s.base degree (PotentialEntry.read pairing w.val)
    ∀ j ∈ d.adjointSet, ∀ ε > 0, allPositive [[]]
      ((CertificateScalars.adjointInclusion (parameters s)).eval
        (CertificateScalars.adjointInclusionArgsFor d j (fun i => cap i j) ε)) := by
  let v : (scalarInclusionCertificate s extra blocks src shells offset).witness := scalarInclusionWitness s extra blocks a reps secants src shells offset w
  have h := InstanceData.Reduction.Native.scalar_inclusion_residual s source shells offset pairing
    (inclusionBase s source) v reps (fun ε hε => ⟨.nil, (PotentialEntry.positiveSlack_mem _ _).2 (fun _ => hε)⟩)
  exact h

theorem scalarAdjointDefect_nonneg :
    let d := (InstanceData.Reduction.Native.decodePacked s source shells offset w.val reps).cert
    ∀ j ∈ d.adjointSet, 0 ≤ d.adjointDefect j := by
  intro d j hj
  let v : (scalarInclusionCertificate s extra blocks src shells offset).witness := scalarInclusionWitness s extra blocks a reps secants src shells offset w
  let base := inclusionBase s source
  let l := InstanceData.Reduction.Native.entriesLayout s source shells offset
  let t := OffsetEnclosure.shiftLayout s.base.base.base
  let cap := ReductionActuatorPairing.cap s.base degree (PotentialEntry.read pairing w.val)
  have same : AdjointInclusionCandidate.Matches t (ReductionEntriesPacked.inclusionLayout l pairing) w.val d cap :=
    InstanceData.Reduction.Native.scalar_inclusion_matches s source shells offset w.val reps pairing
  have passed := (AdjointInclusionCandidate.residual_of_witness t
    (ReductionEntriesPacked.inclusionLayout l pairing) base v d cap same
    (fun ε hε => ⟨.nil, (PotentialEntry.positiveSlack_mem _ _).2 (fun _ => hε)⟩)).1
  have active : t.adjoint j := by
    rw [same.active] at hj
    exact (Finset.mem_filter.mp hj).2
  have mem : signRegion s source j ∈ signRegions s source :=
    List.mem_map_of_mem (List.mem_filter.mpr ⟨List.mem_finRange j, active⟩)
  apply (nonnegative_iff_positive_slack _).mpr
  intro ε hε
  let x : Tensor R0 := fun _ => ε
  let view := AdjointDefectScalars.capMap (source).adjointDefects j .total
  have hp := passed (.cons x .nil) ((PotentialEntry.positiveSlack_mem _ _).2 (fun _ => hε))
  have h := PotentialEntry.member_mem (signRegions s source) _ w.val (.cons x .nil) hp _ mem
  have sign := (PotentialEntry.onView_mem view capSign w.val x).mp h
  unfold Region.Mem capSign at sign
  have positive := sign.1 scalarCoord
  simp only [withVars, scalarSlot, Step.eval, Expr.eval,
    selectTensors, sumPositions, lookup, Tuple.get, x] at positive
  have readCap (i : Coord []) : PotentialEntry.read view w.val i = d.adjointDefect j :=
    (congrArg (PotentialEntry.read view w.val) (funext fun k => Fin.elim0 k)).trans (same.defect j)
  simp only [readCap] at positive
  simpa [Coord] using positive

end

end
end AlpogeBuckmaster.Translation.CellReduction
