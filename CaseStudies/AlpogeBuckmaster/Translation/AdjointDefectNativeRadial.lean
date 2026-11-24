import Translation.AdjointDefectNativeFamily
import Translation.AdjointDefectNativePrefix
import Translation.ReductionAdjointDefect

namespace AlpogeBuckmaster.Translation.InstanceData.Reduction.Native

open NumericalCertificates RealNode Breakdown AdjointDefectEnclosure
open private projections_eval from Auxiliary.AdjointEnclosureData
open private one from Translation.AppendBlock
open private enclosureInput_eval from Translation.AdjointEnclosureCandidate

noncomputable section

abbrev adjointProfiles (s : Reduction.Layout n width c e m) := ReductionAdjointDefect.shells s.base

private def nativeDefectRoot (s : Reduction.Layout n width c e m) (a : Sources s P) :
    TensorMap [P] [ReductionAdjoint.Data s.base] :=
  a.reduction.pipeMaps (ReductionView.reductionInput s.base s.model width)

private def knotColumn (e : AdjointEnclosure.Layout n) :
    TensorMap [AdjointEnclosure.Data e] [Vec (AdjointEnclosure.knotsCount e)] :=
  let shift := (AdjointEnclosure.projections e).pipeMaps (.ret (.cons (.next .here) .nil))
  let base := AppendBlock.prefixMap (AdjointEnclosure.headWidth e) (AdjointEnclosure.blockWidth e)
  (base.pipeMaps shift).pipeMaps (tensorMap [w] =>
    letTensor knots : Vec (AdjointEnclosure.knotsCount e) := ShiftEnclosure.slice w (ShiftEnclosure.offKnot (AdjointEnclosure.shift e));
    yieldTensors [knots])

/-- Every defect energy uses the radial knots already checked in the
adjoint enclosure on the same parent. -/
def nativeDefectKnots (s : Reduction.Layout n width c e m) (a : Sources s P) :
    TensorMap [P] [Vec (adjointProfiles s+2)] :=
  let en := ReductionAdjoint.enclosure s.base
  (nativeDefectRoot s a).pipeMaps ((AdjointEnclosureCandidate.enclosureInput en
    (ReductionAdjoint.adjointInput s.base.base)).pipeMaps (knotColumn en))

set_option maxHeartbeats 900000 in
private theorem knotColumn_read (e : AdjointEnclosure.Layout n) (w : Tensor (AdjointEnclosure.Data e)) :
    PotentialEntry.read (knotColumn e) w = AdjointEnclosure.knotData e w := by
  unfold knotColumn PotentialEntry.read
  erw [TensorMap.pipeMaps_eval, TensorMap.pipeMaps_eval, TensorMap.pipeMaps_eval]
  have base := one ((AppendBlock.prefixMap (AdjointEnclosure.headWidth e) (AdjointEnclosure.blockWidth e)).eval (.cons w .nil))
  erw [base, projections_eval]
  rfl

set_option maxHeartbeats 1200000 in
theorem nativeDefectKnots_geometry (s : Reduction.Layout n width c e m) (a : Sources s P)
    (w : Tensor P) (pass : IncludedAt (a.data w) (Reduction.certificate s).premise (Reduction.certificate s).conclusion) :
    let knots := vectorEntry (PotentialEntry.read (nativeDefectKnots s a) w)
    knots 0 = 0 ∧ ∀ i < adjointProfiles s+1, knots i < knots (i+1) := by
  let rwit := Reduction.rootWitness s (⟨a.data w,pass⟩ : (Reduction.certificate s).witness)
  let e := ReductionAdjoint.enclosure s.base
  let inp := AdjointEnclosureCandidate.enclosureInput e (ReductionAdjoint.adjointInput s.base.base)
  have root : PotentialEntry.read (nativeDefectRoot s a) w = rwit.val :=
    PotentialEntry.read_pipe a.reduction (ReductionView.reductionInput s.base s.model width) w
  have readInput : PotentialEntry.read inp rwit.val = ReductionAdjoint.enclosureData s.base rwit.val :=
    congrArg (fun x : Tuple Tensor [AdjointEnclosure.Data e] => x.get .here)
      (enclosureInput_eval e (ReductionAdjoint.adjointInput s.base.base) rwit.val)
  have knot : PotentialEntry.read (nativeDefectKnots s a) w = ReductionAdjointDefect.knots s.base rwit.val :=
    calc
      _ = PotentialEntry.read (inp.pipeMaps (knotColumn e)) (PotentialEntry.read (nativeDefectRoot s a) w) :=
        PotentialEntry.read_pipe (nativeDefectRoot s a) (inp.pipeMaps (knotColumn e)) w
      _ = PotentialEntry.read (inp.pipeMaps (knotColumn e)) rwit.val := congrArg (PotentialEntry.read (inp.pipeMaps (knotColumn e))) root
      _ = PotentialEntry.read (knotColumn e) (PotentialEntry.read inp rwit.val) :=
        PotentialEntry.read_pipe inp (knotColumn e) rwit.val
      _ = _ := (congrArg (PotentialEntry.read (knotColumn e)) readInput).trans
        (knotColumn_read e (ReductionAdjoint.enclosureData s.base rwit.val))

  rw [knot]
  exact ReductionAdjointDefect.knots_geometry _ rwit

private def envelopeSample (knots heights : TensorMap [P] [Vec (m+2)]) (k : ℕ) :
    TensorMap [P,Vec k,R0,Vec 3] [Vec 3] :=
  let data : TensorMap [P,Vec k,R0,Vec 3] [P] := tensorMap [w,_q,_σ,_y] => yieldTensors [w]
  let point : TensorMap [P,Vec k,R0,Vec 3] [Vec 3] := tensorMap [_w,_q,_σ,y] => yieldTensors [y]
  (((data.pipeMaps knots).pairMaps (data.pipeMaps heights)).pairMaps point).pipeMaps (tensorMap [ks,hs,y] =>
    letTensor radiusSq : R0 := ShiftEnclosure.normSq y;
    letTensor radius : R0 := ∑ᵀ over [radiusSq] => Expr.sqrt radiusSq;
    letTensor b : R0 := ShiftEnclosure.envelope m hs ks radius;
    letTensor out : Vec 3 := ∑ᵀ (i) over [b] => δ[i,0]*b;
    yieldTensors [out])

/-- A radial bound is supplied by packed heights and a named cap. Programs
that need a bound at displaced samples read the same envelope as its integral. -/
def nativeDefectRadial (s : Reduction.Layout n width c e m) (a : Sources s P)
    (heights : TensorMap [P] [Vec (adjointProfiles s+2)]) (bound : TensorMap [P] [R0]) :
    EnergyLayout P (adjointProfiles s) (parameters s) :=
  let knots := nativeDefectKnots s a
  { knots := knots, heights := heights, bound := bound, sample := envelopeSample knots heights (parameters s) }

end
end AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
