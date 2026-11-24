import Translation.TreeCandidateProgramTools

namespace AlpogeBuckmaster.Translation.TreeCandidate.Program
open NumericalCertificates RealNode
open private member_of_fold from Auxiliary.CellMesh
noncomputable section

private theorem fold_mem_of_members (rs : List (Region P T)) (w : Tensor P) (x : Tuple Tensor T)
    (h : ∀ r ∈ rs, r.Mem w x) : (rs.foldr Region.inter ⟨[],.ret .nil⟩).Mem w x := by
  induction rs with
  | nil => trivial
  | cons r rs ih =>
    rw [List.foldr_cons, Region.inter_mem]
    refine ⟨h r List.mem_cons_self, ih ?_⟩
    exact fun q hq => h q (List.mem_cons_of_mem _ hq)

/-- A projection of a passing checklist preserves the original payload and
adversary query. -/
def subWitness {rs qs : List (Region P (Tests width))} (w : (certificate rs).witness)
    (subset : qs ⊆ rs) : (certificate qs).witness :=
  ⟨w.val,fun x positive => by
    apply fold_mem_of_members qs w.val x
    intro r hr
    exact member_of_fold rs _ w.val x (w.property x positive) r (subset hr)⟩

end
end AlpogeBuckmaster.Translation.TreeCandidate.Program
