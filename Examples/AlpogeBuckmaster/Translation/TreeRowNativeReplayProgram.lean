import Translation.TreeRowNativeReasonData
import Translation.TreeRowNativeBasicProgram
import Translation.TreeRowNativeLeafMetadata
import Translation.TreeRowNativeUnused
import Translation.TreeRowNativeDerivedProgram
import Translation.TreeRowNativeFluxProgram
import Translation.TreeRowNativeNormalProgram
import Translation.TreeRowNativeSplitInstalled
import Translation.TreeGaugeNativeLayout
import Translation.TreeCandidateProgramSubset

namespace AlpogeBuckmaster.Translation.TreeRowNative
open NumericalCertificates TreeCandidate.Program TreeCandidate.Static
open CellCalculusRecord (FiniteLayout NativeVar NativePivotBases)
open TreeRowReason (EvaluationChoice)
open private partChecks from Translation.TreeRowNativeChecks
noncomputable section

variable {shift : RowShift.Layout n} {l : FiniteLayout P shift k} {p : TreeCandidate.Static.Plan l}
  {q : KeyTable P shift p.keys}

variable {z : Plan p} {g : TreeGaugePhysical.NativeLayout p q} {K : Fin n} {b : NativeVar shift K}
variable (cell : Values P P) (tree : Values P p.Data) (m : Sources z P) (basis : NativePivotBases P shift)

def ReasonReplayData.regions (data : ReasonReplayData z g K b) : List (Region P (Tests p.width)) :=
  match data with
  | .key choice parts addresses _ => keyReasonRegions q cell tree K b addresses choice parts
  | .split _ f _ tag => f.regions (q.columnMap l cell) (Code.splitSources (m K b) tag) tree
  | .flux f _ => f.regions z (q.columnMap l cell) cell tree
  | .derived _ order used tag => z.derivedRegions tree m basis order used tag
  | .normal _ f tag => f.regions z cell tree (Code.normalCoefficients (m K b) tag)
  | .leaf conj source parts _ => [leafRegion p K b source conj parts]
  | .unused _ => unusedRegions p cell tree K b

variable (data : ∀ K b, ReasonReplayData z g K b)

def Plan.reasonRegions : List (Region P (Tests p.width)) :=
  partChecks z tree ++ (List.finRange n).flatMap (fun K =>
    (Finset.univ : Finset (NativeVar shift K)).toList.flatMap fun b => (data K b).regions cell tree m basis)

def Plan.reasonCertificate : Certificate P (Tests p.width) :=
  certificate (Plan.reasonRegions cell tree m basis data)

def Plan.reasonPartPass (w : (Plan.reasonCertificate cell tree m basis data).witness) :
    (z.partCertificate tree).witness :=
  subWitness w (fun _ h => List.mem_append_left _ h)

/-- Recover the residuals for one native datum from the shared reason certificate. -/
theorem Plan.reasonPassed (w : (Plan.reasonCertificate cell tree m basis data).witness)
    (K : Fin n) (b : NativeVar shift K) :
    ∀ r ∈ (data K b).regions cell tree m basis, ∀ ε > 0, r.Mem w.val (tests (fun _ => 0) ε) := by
  intro r hr ε hε
  apply witness_mem _ w r _ _ ε hε
  exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨K, List.mem_finRange _, List.mem_flatMap.mpr
    ⟨b, Finset.mem_toList.mpr (Finset.mem_univ b), hr⟩⟩)

end
end AlpogeBuckmaster.Translation.TreeRowNative
