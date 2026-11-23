import Certificate.OffsetEnclosureCandidate
import Certificate.ReductionAdjoint
import Certificate.Offset

namespace AlpogeBuckmaster.Translation.ReductionStiffOffset
open NumericalCertificates RealNode
open InstantiationCandidate (Layout)
open private dataMap from Certificate.AppendBlock
open private inputRefs from NumericalCertificates.DSL

abbrev shift (s : Layout n) := OffsetEnclosure.shiftLayout s
abbrev k (s : Layout n) := ReductionCandidate.parameters s
abbrev Inputs (s : Layout n) :=
  [ShiftEnclosure.Data (shift s), AdjointLinks.Coefficients (k s), Vec (k s), R0]

/-- The offset bound uses this reduction's shift table and affine coefficients. -/
def inputs (s : Layout n) (view : TensorMap [P] [ReductionCandidate.Data s]) :
    TensorMap (P :: ReferenceInstantiation.Tests s) (Inputs s) :=
  let affine := AppendBlock.suffixMap (ReductionCandidate.width s) (ReductionCandidate.linksWidth s)
  let point : TensorMap (P :: ReferenceInstantiation.Tests s) [Vec (k s), R0] :=
    tensorMap [_w, ε, _r, _x, _v, z, _σ, _y, _h] => yieldTensors [z, ε]
  ((dataMap (view.pipeMaps (OffsetEnclosure.shiftInput s)) (ReferenceInstantiation.Tests s)).pairMaps
    (dataMap (view.pipeMaps affine) (ReferenceInstantiation.Tests s))).pairMaps point

def tangent {k : ℕ} (c : Slot Γ (AdjointLinks.Coefficients k)) : Step Γ (Mat k k) :=
  ∑ᵀ (i,j) over [c[h] as v] => δ[h, .integer k + (i * .integer k + j)] * v

def multiplierArgs (k : ℕ) :
    TensorMap [AdjointLinks.Coefficients k, Vec k] [Vec k,R0,Vec k,Vec k,Mat k k] :=
  tensorMap [coeff,q] =>
    letTensor zero : R0 := ∑ᵀ over [] => 0;
    letTensor freq : Vec k := ∑ᵀ (_i) over [] => 0;
    letTensor centre : Vec k := ShiftEnclosure.slice coeff 0;
    letTensor tangent : Mat k k := tangent coeff;
    yieldTensors [q,zero,freq,centre,tangent]

def multiplier (k : ℕ) : TensorMap [AdjointLinks.Coefficients k, Vec k] [Vec k] :=
  (multiplierArgs k).pipeMaps <| (Offset.affine k).pipeMaps
    (tensorMap [_freq,mult] => yieldTensors [mult])

def point (s : Layout n) : TensorMap (Inputs s) [Vec (k s)] :=
  let seed : TensorMap (Inputs s) [ShiftEnclosure.Data (shift s), Vec (k s)] :=
    tensorMap [w,_coeff,z,_ε] => yieldTensors [w,z]
  seed.pipeMaps (ShiftEnclosure.projectSeed (shift s))

def multInput (s : Layout n) : TensorMap (Inputs s ++ [Vec (k s)])
    [AdjointLinks.Coefficients (k s), Vec (k s)] :=
  tensorMap [_w,coeff,_z,_ε,q] => yieldTensors [coeff,q]

def prepare (s : Layout n) : TensorMap (Inputs s ++ [Vec (k s)] ++ [Vec (k s)])
    [Flags (k s), Mat (k s) (k s), Vec (k s), Vec (k s), Vec (k s), R0, R0] :=
  tensorMap [w,_coeff,_z,ε,q,mult] =>
    letTensor flags : Flags (k s) := ShiftEnclosure.flags (shift s);
    letTensor planes : Frame.Data (k s) := ShiftEnclosure.framePlanes (shift s) w;
    letTensor frame : Mat (k s) (k s) := Frame.plane planes 0;
    letTensor scale : Vec (k s) := ShiftEnclosure.slice w (ShiftEnclosure.offScale (shift s));
    letTensor bound : R0 := ShiftEnclosure.readAt w ScalarField.stiffOffset.column;
    yieldTensors [flags,frame,mult,scale,q,bound,ε]

def stiffArgs (s : Layout n) :
    TensorMap (Inputs s) [Flags (k s), Mat (k s) (k s), Vec (k s), Vec (k s), Vec (k s), R0, R0] :=
  (TensorMap.pairMaps (.ret (inputRefs (Inputs s))) (point s)).pipeMaps
    ((TensorMap.pairMaps (.ret (inputRefs _))
      ((multInput s).pipeMaps (multiplier (k s)))).pipeMaps (prepare s))

def check (s : Layout n) (view : TensorMap [P] [ReductionCandidate.Data s]) :
    Region P (ReferenceInstantiation.Tests s) :=
  ⟨[[]], (inputs s view).pipeMaps ((stiffArgs s).pipeMaps (Parameters.stiffOffset (k s)))⟩

/-- Read the same reduction prefix used by all the cumulative decoders. -/
def reductionView (s : ReductionAdjoint.Layout n) :
    TensorMap [ReductionAdjoint.Data s] [ReductionCandidate.Data s.base.base] :=
  (AppendBlock.prefixMap (ReductionAdjoint.width s) (AdjointEnclosure.blockWidth (ReductionAdjoint.enclosure s))).pipeMaps <|
    (AppendBlock.prefixMap (FrozenEnclosureCandidate.potentialsWidth s.base)
      (FrozenEnclosureCandidate.blockWidth s.base.base)).pipeMaps
      (AppendBlock.prefixMap (LinkedPotentials.width s.base) s.base.extraWidth)

/-- Add the stiff offset check without changing the stored coefficients or test seeds. -/
def extend (s : Layout n) (view : TensorMap [P] [ReductionCandidate.Data s])
    (base : Certificate P (ReferenceInstantiation.Tests s)) :
    Certificate P (ReferenceInstantiation.Tests s) :=
  ⟨base.premise, base.conclusion.inter (check s view)⟩

def certificate (s : ReductionAdjoint.Layout n) :
    Certificate (ReductionAdjoint.Data s) (ReductionAdjoint.Tests s) :=
  extend s.base.base (reductionView s) (ReductionAdjoint.certificate s)

end AlpogeBuckmaster.Translation.ReductionStiffOffset
