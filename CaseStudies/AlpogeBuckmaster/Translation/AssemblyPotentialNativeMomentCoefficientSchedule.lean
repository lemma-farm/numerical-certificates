import Translation.AssemblyPotentialNativeMomentDensityProgram
import Translation.AssemblyPotentialNativeMoments

namespace AlpogeBuckmaster.Translation.AssemblyPotential.ProfileProgram

open NumericalCertificates RealNode ComplexNode TreeCandidate.Program
open AssemblyCellBlocks.Packed CellCalculusRecord AssemblyGamma
open AssemblyRows.NativeBand (CoefficientTable tableCoeff)
open private coeff4 from Translation.AssemblyPotentialNativeMoments
noncomputable section

private def oneEntry (f : Column P d) (o : Coord [d+1,d+1]) : Values P (CVec 1) :=
  NativeTensor.tabulate fun _ => NativeTensor.entry f o

def columnEqualityTest (f g : Column P d) (a b : Fin (d+1)) : Certificate P [R0] :=
  coefficientEqualityCertificate (oneEntry f (pairCoord a b)) (oneEntry g (pairCoord a b)) 0

theorem columnEquality_of_pass (f g : Column P d) (w : Tensor P)
    (pass : ∀ a b, let c := columnEqualityTest f g a b
      IncludedAt w c.premise c.conclusion) :
    columnPoly f w = columnPoly g w := by
  unfold columnPoly
  congr 1
  funext a b
  have h := coefficientEquality_of_pass (oneEntry f (pairCoord a b)) (oneEntry g (pairCoord a b))
    w 0 (pass a b)
  simpa only [oneEntry, NativeTensor.tabulate_eval, NativeTensor.entry_eval, tableCoeff] using h

private def keptTerms (M G : Type) [Fintype M] [Fintype G] : List (NativeKeptTerm M G) :=
  let labels := (Finset.univ : Finset M).toList
  let pairs := labels.flatMap fun a => labels.flatMap fun b =>
    [NativeKeptTerm.upper a b, NativeKeptTerm.mixed a b]
  let singles := labels.flatMap fun a =>
    [NativeKeptTerm.localPart a, .absorb a, .error a, .long a, .high a]
  let groups := (Finset.univ : Finset G).toList.flatMap fun g => labels.map (NativeKeptTerm.group g)
  pairs ++ singles ++ groups

variable {shift : RowShift.Layout n} {l : FiniteLayout P shift k} {p : CellPlan n}
    {a : p.Inputs P l.rowCount k} (m : PotentialMomentLayout l a)
    (o : DensityOperands l) (b : LocalOperands P n)

def candidateKeptColumn (K : Fin n)
    (term : NativeKeptTerm (shift.mesh.cells K).resolved (Fin (a.couplingCodes K).groups))
    (i j : Fin (l.rowCount K)) : Column P (m.keptDegree K) :=
  NativeTensor.tabulate fun r => NativeTensor.entry (m.kept K term) (coeff4 i j (r 0) (r 1))

def densityCompareDegree (K : Fin n) : ℕ :=
  max (o.coreDegree K + 1) (m.keptDegree K)

def densityTest (K : Fin n)
    (term : NativeKeptTerm (shift.mesh.cells K).resolved (Fin (a.couplingCodes K).groups))
    (i j : Fin (l.rowCount K)) (r s : Fin (densityCompareDegree m o K + 1)) : Certificate P [R0] :=
  columnEqualityTest (padColumn (o.densityColumn (a := a) b K term i j) _)
    (padColumn (candidateKeptColumn m K term i j) _) r s

private def densityRegions : List (Region P [R0]) :=
  (List.finRange n).flatMap fun K =>
    (keptTerms (shift.mesh.cells K).resolved (Fin (a.couplingCodes K).groups)).flatMap fun t =>
    (List.finRange (l.rowCount K)).flatMap fun i =>
    (List.finRange (l.rowCount K)).flatMap fun j =>
    (List.finRange (densityCompareDegree m o K + 1)).flatMap fun r =>
    (List.finRange (densityCompareDegree m o K + 1)).map fun s =>
      (densityTest m o b K t i j r s).conclusion

def densityCertificate : Certificate P [R0] where
  premise := ⟨[[]], .ret (.cons (.next .here) .nil)⟩
  conclusion := (densityRegions m o b).foldr Region.inter ⟨[], .ret .nil⟩


end
end AlpogeBuckmaster.Translation.AssemblyPotential.ProfileProgram
