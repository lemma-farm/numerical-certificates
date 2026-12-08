import Certificate.JetSpline

namespace AlpogeBuckmaster.Translation.JetSpline
open NumericalCertificates RealNode

/-- Check a contiguous block of packed real entries against a positive slack. -/
def zeroBlock (start : ℕ) (w : Slot Γ (Vec m)) (ε : Slot Γ R0) : Step Γ (Vec n) :=
  ∑ᵀ (i) over [w[j] as v, ε] => δ[j, .integer start+i] * (ε-|v|)

/-- Certify compact radial support starting at knot `cut`. A row has two
real entries per complex coefficient. The suffix of nodal rows and the
suffix of bubble rows are separate contiguous blocks in the common tensor. -/
def compactTail (t x : Axis) (cut : Fin t.cells) : Certificate (Data t x) [R0] where
  premise := (mesh t x).premise
  conclusion := Region.inter (mesh t x).conclusion
    ⟨[[(t.cells+1-cut.val)*t.depth*(2*x.width)],[(t.cells-cut.val)*t.bubbles*(2*x.width)]],
      tensorMap [w, ε] =>
        letTensor nodes : Vec ((t.cells+1-cut.val)*t.depth*(2*x.width)) :=
          zeroBlock (t.cells+1+(x.cells+1)+cut.val*t.depth*(2*x.width)) w ε;
        letTensor bubbles : Vec ((t.cells-cut.val)*t.bubbles*(2*x.width)) :=
          zeroBlock (t.cells+1+(x.cells+1)+(t.nodes+cut.val*t.bubbles)*(2*x.width)) w ε;
        yieldTensors [nodes,bubbles]⟩

end AlpogeBuckmaster.Translation.JetSpline
