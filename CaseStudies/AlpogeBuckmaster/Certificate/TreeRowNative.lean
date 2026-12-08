import Certificate.TreeCandidateProgramTools
import Certificate.ComplexNode

namespace AlpogeBuckmaster.Translation.TreeRowNative
open NumericalCertificates RealNode ComplexNode TreeCandidate.Program

/-- Each declared split tile has its own interval, test table, and combination coefficients. -/
structure SplitSources (P : TensorTy) (tiles testRows testPowers terms : ℕ) where
  lower : Values P (Vec tiles)
  upper : Values P (Vec tiles)
  test : Values P ⟨.real,[tiles,testRows,testPowers]⟩
  coefficient : Values P (Mat tiles terms)

end AlpogeBuckmaster.Translation.TreeRowNative
