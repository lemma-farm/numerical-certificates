import Translation.AssemblyEntryChecksNativeBlockSources
import Translation.TreeCandidateIntVector

namespace AlpogeBuckmaster.Translation.AssemblyEntryChecksNative

open NumericalCertificates RealNode ComplexNode TreeCandidate.Program
open Breakdown.CertCell CellCalculus Assembly AssemblyRows AssemblyCellBlocks
open TreeCandidate.Packed (intVector intVector_read intMatrix)
open private intSum from Certificate.TreeCandidatePack
open private lookup from NumericalCertificates.Real
open private eval_intSum from Translation.TreeCandidateIntVector
noncomputable section

private theorem intMatrix_read (f : Fin n → Fin m → ℤ) (w : Tensor (CVec total)) (i : Fin n) (j : Fin m) :
    read (intMatrix f) w (pairCoord i j) = f i j := by
  change (intSum n (fun a => intSum m (fun b => .mul
    (.mul (.delta (.sub (.var (.outputAxis 0)) (.integer a.val)))
      (.delta (.sub (.var (.outputAxis 1)) (.integer b.val)))) (.integer (f a b))))).eval
        (lookup (pairCoord i j) .nil .nil) = f i j
  simp_rw [eval_intSum]
  change (∑ a : Fin n, ∑ b : Fin m,
    (if (i.val : ℤ)-a.val=0 then 1 else 0) * (if (j.val : ℤ)-b.val=0 then 1 else 0) * f a b) = _
  simp [sub_eq_zero, Fin.ext_iff.symm, ite_mul]

variable {D : CellLayerData k C e m} {R : CellCalculusEntry D} {T : TreeEntry D R}
    (L : Axes D R) (block : Values P (CVec (AssemblyCellBlocks.Packed.width L)))
    (codes : ∀ K, AssemblyCellBlocks.Packed.Codes (L.cell K))

/-- Ownership keys are discrete static data from the original cell block.
Neither labels nor test indices are read as real-valued witness data. -/
def ownerKeys (K : Fin D.mesh.count) : Values P (Flags (L.cell K).rows) :=
  block.pipeMaps (intVector fun i => (Encodable.encode
    (((codes K).rowLabels i 0, (codes K).rowLabels i 1), (codes K).rowTests i) : ℤ))

theorem ownerKeys_eval (s : Seeds D R T) (w : Tensor P) (K : Fin D.mesh.count) :
    read (ownerKeys L block codes K) w =
      ownershipKeys (rowAddress (decodeEntries L (AssemblyCellBlocks.Packed.tables L codes block w) s).assembly K) := by
  rw [ownerKeys, read_pipeMaps]
  change ((intVector _).eval (.cons (read block w) .nil)).get .here = _
  rw [intVector_read]
  funext o
  let i : Fin (L.cell K).rows := o 0
  change (Encodable.encode (((codes K).rowLabels i 0, (codes K).rowLabels i 1),
    (codes K).rowTests i) : ℤ) =
      Encodable.encode ((read (intMatrix (codes K).rowLabels) (read block w) (pairCoord i 0),
        read (intMatrix (codes K).rowLabels) (read block w) (pairCoord i 1)), (codes K).rowTests i)
  rw [intMatrix_read, intMatrix_read]

def expectedKeys (K : Fin D.mesh.count) : Values P (Flags (Fintype.card (TestedIndex D K))) :=
  block.pipeMaps (intVector fun i => (Encodable.encode
    (testedAddress ((Fintype.equivFin (TestedIndex D K)).symm i)) : ℤ))

theorem expectedKeys_eval (K : Fin D.mesh.count) (w : Tensor P) :
    read (expectedKeys L block K) w =
      ownershipKeys (testedAddress ∘ (Fintype.equivFin (TestedIndex D K)).symm) := by
  rw [expectedKeys, read_pipeMaps]
  change ((intVector _).eval (.cons (read block w) .nil)).get .here = _
  rw [intVector_read]
  rfl

end
end AlpogeBuckmaster.Translation.AssemblyEntryChecksNative
