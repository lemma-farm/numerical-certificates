import Certificate.OffsetEnclosureCandidate
import Certificate.Offset

namespace AlpogeBuckmaster.Translation.OffsetEnclosure

open NumericalCertificates RealNode
open InstantiationCandidate (Layout)

abbrev SumInputs (k : ℕ) :=
  [Flags k, Vec k, Vec k, R0, Vec k, Vec k, Mat k k, Mat k k, Offset.Cubes k, Offset.Cubes k, R0, Vec k]

private def centreColumn (s : Layout n) (m e : ℕ) (b : Slot Γ (Block s m)) : Step Γ (Vec (count s)) :=
  ∑ᵀ (j) over [b[a] as x] =>
    δ[a, (j * .integer (coefficients (count s))) * .integer (3+m) + .integer e] * x

private def linearColumn (s : Layout n) (m e : ℕ) (b : Slot Γ (Block s m)) :
    Step Γ (Mat (count s) (count s)) :=
  ∑ᵀ (j,i) over [b[a] as x] =>
    δ[a, (j * .integer (coefficients (count s)) + (1+i)) * .integer (3+m) + .integer e] * x

private def quadraticColumn (s : Layout n) (m e : ℕ) (b : Slot Γ (Block s m)) : Step Γ (Offset.Cubes (count s)) :=
  ∑ᵀ (j,i,l) over [b[a] as x] =>
    δ[a, (j * .integer (coefficients (count s)) + (1 + .integer (count s) + i * .integer (count s) + l)) *
      .integer (3+m) + .integer e] * x

private def farColumns (s : Layout n) (m : ℕ) (b : Slot Γ (Block s m)) : Step Γ (Vec (count s)) :=
  ∑ᵀ (j) over [b[a] as x] =>
    δ[a, .integer (pairingWidth (count s) m) + 2*(j+1) + 1] * x

/-- Use the exact proposal, error and tail slots of the checked offset block
in Appendix B's charge sum, together with the original coordinate radii. -/
def sumInput (s : Layout n) (m : ℕ) :
    TensorMap [ShiftEnclosure.Data (shiftLayout s), Block s m] (SumInputs (count s)) :=
  let t := shiftLayout s
  let k := count s
  tensorMap [w,b] =>
    letTensor flags : Flags k := ShiftEnclosure.flags t;
    letTensor radius : Vec k := ShiftEnclosure.slice w (ShiftEnclosure.offRadius t);
    letTensor scale : Vec k := ShiftEnclosure.slice w (ShiftEnclosure.offScale t);
    letTensor stiff : R0 := ShiftEnclosure.readAt w ScalarField.stiffRadius.column;
    letTensor c : Vec k := centreColumn s m 0 b;
    letTensor ce : Vec k := centreColumn s m 1 b;
    letTensor l : Mat k k := linearColumn s m 0 b;
    letTensor le : Mat k k := linearColumn s m 1 b;
    letTensor q : Offset.Cubes k := quadraticColumn s m 0 b;
    letTensor qe : Offset.Cubes k := quadraticColumn s m 1 b;
    letTensor d : R0 := ShiftEnclosure.readAt b (tailOffset k m 0 + 1);
    letTensor a : Vec k := farColumns s m b;
    yieldTensors [flags,radius,scale,stiff,c,ce,l,le,q,qe,d,a]

def offsetCharges (s : Layout n) (m : ℕ) : TensorMap [Data s m] [Vec (count s)] :=
  let head := (AppendBlock.prefixMap (baseWidth s) (blockWidth (count s) m)).pipeMaps (shiftInput s)
  let tail := AppendBlock.suffixMap (baseWidth s) (blockWidth (count s) m)
  (head.pairMaps tail).pipeMaps ((sumInput s m).pipeMaps (Offset.sum (count s)))

end AlpogeBuckmaster.Translation.OffsetEnclosure
