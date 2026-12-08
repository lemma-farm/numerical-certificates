import Certificate.AssemblyCouplingPacked
import Certificate.TreeGaugeKernel

namespace AlpogeBuckmaster.Translation.AssemblyGamma
open NumericalCertificates RealNode ComplexNode

/-- Read a single mode's matrix from the common coupling table. -/
def gammaSlice (m cols : ℕ) (mode : Fin m) : TensorMap [⟨.complex,[m,cols,cols]⟩] [CMat cols cols] :=
  tensorMap [g] =>
    letTensor a : CMat cols cols := ∑ᵀ (i,j) over [g[h,i,j] as z] => δ[h,.integer mode.val]*z;
    yieldTensors [a]

/-- The paper evaluates these quadratic form comparisons on real vectors. -/
def realDifference (n : ℕ) : TensorMap [CMat n n,CMat n n] [CMat n n] :=
  tensorMap [a,b] =>
    letTensor r : CMat n n := ∑ᵀ (i,j) over [a[i,j] as u,b[i,j] as v] => Expr.toComplex (u.re-v.re);
    yieldTensors [r]

private def adjointRange (n r : ℕ) : TensorMap [CMat n r] [CMat r n] :=
  tensorMap [b] =>
    letTensor adjoint : CMat r n := ∑ᵀ (i,j) over [b[j,i] as z] => Expr.pair z.re (-z.im);
    yieldTensors [adjoint]

private def realEntries (r : ℕ) : TensorMap [CMat r r] [CMat r r] :=
  tensorMap [a] =>
    letTensor out : CMat r r := ∑ᵀ (i,j) over [a[i,j] as z] => Expr.toComplex z.re;
    yieldTensors [out]

/-- Restrict an exact kept residual to the native row columns. -/
def keptRestriction (n r : ℕ) : TensorMap [CMat n r,CMat n n] [CMat r r] :=
  let range : TensorMap [CMat n r,CMat n n] [CMat n r] := .ret (.cons .here .nil)
  let form : TensorMap [CMat n r,CMat n n] [CMat n n] := .ret (.cons (.next .here) .nil)
  let left := ((range.pipeMaps (adjointRange n r)).pairMaps form).pipeMaps (TreeGauge.complexProduct r n n)
  ((left.pairMaps range).pipeMaps (TreeGauge.complexProduct r n r)).pipeMaps (realEntries r)

end AlpogeBuckmaster.Translation.AssemblyGamma
