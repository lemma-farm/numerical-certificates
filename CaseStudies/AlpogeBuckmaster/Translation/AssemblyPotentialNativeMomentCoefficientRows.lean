import Translation.AssemblyPotentialNativeMomentCoefficientSchedule
import Translation.CellReductionCoverCertificate

namespace AlpogeBuckmaster.Translation.AssemblyPotential.ProfileProgram

open NumericalCertificates RealNode ComplexNode TreeCandidate.Program
open AssemblyCellBlocks.Packed CellCalculusRecord AssemblyGamma
open AssemblyRows.NativeBand (tableCoeff)
open private member_of_fold from Auxiliary.CellMesh
open private keptTerms densityRegions from Translation.AssemblyPotentialNativeMomentCoefficientSchedule
noncomputable section

private theorem mem_keptTerms {M G : Type} [Fintype M] [Fintype G] (term : NativeKeptTerm M G) :
    term ∈ keptTerms M G := by
  classical
  have here {X : Type} [Fintype X] (i : X) : i ∈ (Finset.univ : Finset X).toList :=
    Finset.mem_toList.mpr (Finset.mem_univ i)
  cases term with
  | upper a b =>
    unfold keptTerms
    apply List.mem_append_left
    apply List.mem_append_left
    exact List.mem_flatMap.mpr ⟨a,here a,List.mem_flatMap.mpr ⟨b,here b,List.mem_cons_self⟩⟩
  | mixed a b =>
    unfold keptTerms
    apply List.mem_append_left
    apply List.mem_append_left
    exact List.mem_flatMap.mpr
      ⟨a,here a,List.mem_flatMap.mpr ⟨b,here b,List.mem_cons_of_mem _ List.mem_cons_self⟩⟩
  | group g a =>
    unfold keptTerms
    apply List.mem_append_right
    exact List.mem_flatMap.mpr ⟨g,here g,List.mem_map.mpr ⟨a,here a,rfl⟩⟩
  | localPart a | absorb a | error a | long a | high a =>
    unfold keptTerms
    apply List.mem_append_left
    apply List.mem_append_right
    exact List.mem_flatMap.mpr ⟨a,here a,by simp⟩

variable {shift : RowShift.Layout n} {l : FiniteLayout P shift k} {p : CellPlan n}
    {a : p.Inputs P l.rowCount k} (m : PotentialMomentLayout l a)
    (o : DensityOperands l) (b : LocalOperands P n)

attribute [local irreducible] Region.Mem DensityOperands.densityColumn candidateKeptColumn
set_option maxHeartbeats 900000 in
theorem densityEquality_of_pass (w : Tensor P)
    (pass : IncludedAt w (densityCertificate m o b).premise (densityCertificate m o b).conclusion)
    (K : Fin n)
    (term : NativeKeptTerm (shift.mesh.cells K).resolved (Fin (a.couplingCodes K).groups))
    (i j : Fin (l.rowCount K)) :
    columnPoly (o.densityColumn (a := a) b K term i j) w =
      columnPoly (candidateKeptColumn m K term i j) w := by
  have test (r s : Fin (densityCompareDegree m o K + 1)) :
      let c := densityTest m o b K term i j r s
      IncludedAt w c.premise c.conclusion := by
    dsimp only
    intro x hx
    have premise : (densityTest m o b K term i j r s).premise = (densityCertificate m o b).premise :=
      rfl
    have folded : ((densityRegions m o b).foldr Region.inter (⟨[],.ret .nil⟩ : Region P [R0])).Mem w x :=
      pass x (premise ▸ hx)
    refine member_of_fold (densityRegions m o b) ⟨[],.ret .nil⟩ w x folded
      (densityTest m o b K term i j r s).conclusion ?_
    unfold densityRegions
    apply List.mem_flatMap.mpr
    refine ⟨K,List.mem_finRange _,?_⟩
    apply List.mem_flatMap.mpr
    refine ⟨term,mem_keptTerms term,?_⟩
    apply List.mem_flatMap.mpr
    refine ⟨i,List.mem_finRange _,?_⟩
    apply List.mem_flatMap.mpr
    refine ⟨j,List.mem_finRange _,?_⟩
    apply List.mem_flatMap.mpr
    exact ⟨r,List.mem_finRange _,List.mem_map.mpr ⟨s,List.mem_finRange _,rfl⟩⟩
  let f := o.densityColumn (a := a) b K term i j
  let g := candidateKeptColumn m K term i j
  let d := densityCompareDegree m o K
  calc
    _ = columnPoly (padColumn f d) w :=
      (padColumn_poly f w (le_max_left (o.coreDegree K + 1) (m.keptDegree K))).symm
    _ = columnPoly (padColumn g d) w :=
      columnEquality_of_pass _ _ w test
    _ = _ := padColumn_poly g w (le_max_right (o.coreDegree K + 1) (m.keptDegree K))

end
end AlpogeBuckmaster.Translation.AssemblyPotential.ProfileProgram
