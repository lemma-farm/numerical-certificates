import Certificate.AdjointCandidate
import Certificate.AdjointEnclosureRadial
import Certificate.Adjoint
import Certificate.AppendBlock

namespace AlpogeBuckmaster.Translation.AdjointEnclosure
open NumericalCertificates RealNode

abbrev parameterCount (s : AdjointCandidate.Layout n) := s.base.rowShift.shift.chart.parameters

structure Layout (n : ℕ) where
  base : AdjointCandidate.Layout n
  cubic : Fin (parameterCount base) → Bool

abbrev shift (s : Layout n) := s.base.base.rowShift.shift
abbrev adjoints (s : Layout n) := AdjointCandidate.adjointLayout s.base
abbrev count (s : Layout n) := parameterCount s.base
abbrev knotsCount (s : Layout n) := (shift s).shells + 2
abbrev headWidth (s : Layout n) := AdjointCandidate.baseWidth s.base + AdjointCandidate.adjointWidth s.base
abbrev blockWidth (s : Layout n) := 3 * count s + count s * knotsCount s
abbrev Data (s : Layout n) := AppendBlock.Data (headWidth s) (blockWidth s)
abbrev Tests (s : Layout n) := AdjointCandidate.Tests s.base
abbrev Block (s : Layout n) := Vec (blockWidth s)

def power (s : Layout n) (i : Fin (count s)) : ℕ := if s.cubic i then 3 else 2

def heightOffset (s : Layout n) (i : Fin (count s)) : ℕ := 3 * count s + i.val * knotsCount s

abbrev Sample (s : Layout n) :=
  [AdjointShape.Data (adjoints s), ShiftEnclosure.Data (shift s), Block s, R0, R0, Vec 3]

def projections (s : Layout n) :
    TensorMap [AdjointCandidate.Data s.base] [AdjointShape.Data (adjoints s), ShiftEnclosure.Data (shift s)] :=
  let adj : TensorMap [AdjointCandidate.Data s.base] [AdjointShape.Data (adjoints s)] :=
    tensorMap [w] =>
      letTensor data : AdjointShape.Data (adjoints s) := AdjointCandidate.adjointView s.base w;
      yieldTensors [data]
  adj.pairMaps ((AdjointCandidate.baseInput s.base).pipeMaps (ShapeCandidate.shiftInput s.base.base))

private def candidateInput (s : Layout n) : TensorMap (Data s :: Tests s) [Data s] :=
  tensorMap [w,_ε,_r,_z,_v,_q,_σ,_y,_h] => yieldTensors [w]

private def pointInputs (s : Layout n) : TensorMap (Data s :: Tests s) [R0,R0,Vec 3] :=
  tensorMap [_w,ε,_r,_z,_v,_q,σ,y,_h] => yieldTensors [ε,σ,y]

def sample (s : Layout n) : TensorMap (Data s :: Tests s) (Sample s) :=
  let base := ((candidateInput s).pipeMaps (AppendBlock.prefixMap (headWidth s) (blockWidth s))).pipeMaps (projections s)
  (base.pairMaps ((candidateInput s).pipeMaps (AppendBlock.suffixMap (headWidth s) (blockWidth s)))).pairMaps (pointInputs s)

/-- The adjoint fields are parameter-independent. Evaluate the selected
field at zero parameter using the chart and coefficients of the prefix. -/
def adjointValue (s : Layout n) (i : Fin (count s)) : TensorMap (Sample s) [Vec 3] :=
  let a := adjoints s
  let args : TensorMap (Sample s) [ProfileField.Data a.chart (a.members i), Vec a.chart.parameters, R0, Vec 3] :=
    tensorMap [adj,_shift,_block,_ε,σ,y] =>
      letTensor field : ProfileField.Data a.chart (a.members i) := AdjointShape.fieldView a.chart (a.members i) (a.offset i) adj;
      letTensor zero : Vec a.chart.parameters := ∑ᵀ (j) over [] => 0;
      yieldTensors [field,zero,σ,y]
  args.pipeMaps (ProfileField.evaluate a.chart (a.members i))

def radialArgs (s : Layout n) (i : Fin (count s)) :
    TensorMap (Vec 3 :: Sample s) [Vec (knotsCount s),Vec (knotsCount s),R0,R0,Vec 3,Vec 3,R0] :=
  tensorMap [value,_adj,sh,block,ε,_σ,y] =>
    letTensor knots : Vec (knotsCount s) := ShiftEnclosure.slice sh (ShiftEnclosure.offKnot (shift s));
    letTensor heights : Vec (knotsCount s) := ShiftEnclosure.slice block (heightOffset s i);
    letTensor sizes : Vec (count s) := ShiftEnclosure.slice block 0;
    letTensor size : R0 := ShiftEnclosure.readAt sizes i.val;
    letTensor l2s : Vec (count s) := ShiftEnclosure.slice block (2 * count s);
    letTensor l2 : R0 := ShiftEnclosure.readAt l2s i.val;
    yieldTensors [knots,heights,size,l2,y,value,ε]

def row (s : Layout n) (i : Fin (count s)) : Region (Data s) (Tests s) :=
  let keep : TensorMap (Sample s) (Sample s) := tensorMap [a,b,v,ε,σ,y] => yieldTensors [a,b,v,ε,σ,y]
  ⟨[[knotsCount s],[],[],[],[]], (sample s).pipeMaps <|
    ((adjointValue s i).pairMaps keep).pipeMaps <|
      (radialArgs s i).pipeMaps (radialChecks (shift s).shells (power s i))⟩

def quadraticArgs (s : Layout n) :
    TensorMap (Sample s) [Flags (count s),Flags (count s),Vec (count s),Vec (count s),R0,R0] :=
  tensorMap [_adj,sh,block,ε,_σ,_y] =>
    letTensor active : Flags (count s) := ShiftEnclosure.flags (shift s);
    letTensor cubic : Flags (count s) := ShiftEnclosure.flags { shift s with adjoint := s.cubic };
    letTensor sizes : Vec (count s) := ShiftEnclosure.slice block 0;
    letTensor quad : Vec (count s) := ShiftEnclosure.slice block (count s);
    letTensor weight : R0 := ShiftEnclosure.readAt sh ScalarField.weight.column;
    yieldTensors [active,cubic,sizes,quad,weight,ε]

def quadraticCheck (s : Layout n) : Region (Data s) (Tests s) :=
  ⟨[[count s],[count s]], (sample s).pipeMaps ((quadraticArgs s).pipeMaps (Adjoint.quadratic (count s)))⟩

def radialRows (s : Layout n) (is : List (Fin (count s))) : Region (Data s) (Tests s) :=
  is.foldr (fun i r => (row s i).inter r) ⟨[], tensorMap [_w,_ε,_r,_z,_v,_q,_σ,_y,_h] => yieldTensors []⟩

def enclosureChecks (s : Layout n) : Region (Data s) (Tests s) :=
  (quadraticCheck s).inter (radialRows s ((List.finRange (count s)).filter (shift s).adjoint))

/-- Extend the checked adjoint candidate with the adjoint sizes, quadratic
coefficients, L² bounds, and radial height tables in one real suffix. -/
def certificate (s : Layout n) : Certificate (Data s) (Tests s) where
  premise := ⟨[[]],.ret (.cons (.next .here) .nil)⟩
  conclusion :=
    let base := (AdjointCandidate.certificate s.base).conclusion
    let baseCheck : Region (Data s) (Tests s) :=
      ⟨base.shapes, (AppendBlock.baseArgs (headWidth s) (blockWidth s) _).pipeMaps base.residuals⟩
    baseCheck.inter (enclosureChecks s)

end AlpogeBuckmaster.Translation.AdjointEnclosure
