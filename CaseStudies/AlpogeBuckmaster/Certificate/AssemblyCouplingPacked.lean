import Certificate.TreeCandidatePack
import Certificate.AssemblyGammaTables

namespace AlpogeBuckmaster.Translation.AssemblyCouplingPacked
open NumericalCertificates RealNode ComplexNode
open TreeCandidate.Packed (fieldOffset)

/-- The mode indices use the same dictionary as the assembly block. -/
structure Codes (modes : ℕ) where
  groups : ℕ
  groupModes : Fin groups → Fin modes → Bool
  groupPartners : Fin groups → Fin modes → Bool
  rowPartners : Fin groups → Fin modes → Bool
  groupHarmonics : Fin groups → Fin modes → Bool
  groupShift : Fin groups → ℤ
  harmonicLabels : Fin modes → Bool
  gammaModes : Fin modes → Bool
  longCut : ℕ

/-- Projection and port matrices, per-cell constants, per-label balances,
per-group constants, gamma weights, and gamma Gram matrices. -/
def fields (vars modes groups k : ℕ) : List ℕ :=
  [vars*vars, vars*vars, 12, modes*2, groups*6, modes, modes*(k+k)*(k+k)]

abbrev Data (vars modes groups k : ℕ) := CVec (fields vars modes groups k).sum

def slice (offset : ℕ) : TensorMap [CVec total] [Data vars modes groups k] :=
  tensorMap [w] =>
    letTensor a : Data vars modes groups k := ∑ᵀ (i) over [w[j] as z] =>
      δ[j,.integer offset+i]*z;
    yieldTensors [a]

def gammaMatrices (offset : ℕ) : TensorMap [CVec total] [⟨.complex,[modes, k+k, k+k]⟩] :=
  tensorMap [w] =>
    letTensor a : ⟨.complex,[modes, k+k, k+k]⟩ := ∑ᵀ (m,i,j) over [w[h] as z] =>
      δ[h,.integer offset+(m*.integer (k+k)+i)*.integer (k+k)+j]*z;
    yieldTensors [a]

end AlpogeBuckmaster.Translation.AssemblyCouplingPacked
