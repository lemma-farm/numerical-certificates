import Translation.TreeCandidateNativeDatum
import Translation.TreeRowNativeBasicProgram
import Translation.TreeRowNativeKey
import Translation.TreeRowNativeLeaf
import Translation.TreeRowNativeUnused
import Translation.TreeRowNativeTags
import Translation.TreeRowConditionsChecked
import Translation.TreeCandidateKeyDictionary

namespace AlpogeBuckmaster.Translation.TreeRowNative
open NumericalCertificates RealNode Breakdown.CertCell CellCalculus Assembly
open Breakdown.CellCert.CellCoordinates (keyOf)
open CellCalculusRecord (FiniteLayout NativeVar)
open TreeCandidate.Program TreeCandidate.Static
open private datumColumns from Translation.TreeRowNativeBasicProgram
noncomputable section
set_option hygiene false
set_option quotPrecheck false
set_option maxRecDepth 2000
set_option maxHeartbeats 1300000

variable {shift : RowShift.Layout n} {l : FiniteLayout P shift k}
variable {p : TreeCandidate.Static.Plan l} (z : Plan p)
    (q : KeyTable P shift p.keys) (cell : Values P P) (tree : Values P p.Data)

variable (m : Sources z P) (v : Tensor P)
    (D : CellLayerData k C e r) (same : l.toLayout.mesh (read cell v) = D.mesh)
    (K : Fin D.mesh.count) (b : PaperVar l (read cell v) D same K)

local notation "w" => read cell v
local notation "keys₀" => q.values l w p D same
local notation "raw" => TreeCandidate.Packed.tables (p.realize w D same keys₀)
  (p.codes w D same keys₀) (read tree v)
local notation "rows" => z.decode w D same m v keys₀ raw
local notation "W" => (TreeRowConditions.decodeRows _ raw rows)
local notation "J" => nativeCell l w D same K
local notation "datum" => datumEquiv l w D same K
local notation "layout₀" => ((l.decodeWithPins w D same).layouts K).layout b.1.1

/-- Key checks read their datum and dictionary columns from the installed cell. -/
theorem keyReasonChecks (choice : TreeRowReason.EvaluationChoice) (parts : Parts p.slaved)
    (addresses : PartCode p × PartCode p) (tag : z.reason J (datum b) = .key choice parts)
    (pass : ∀ r ∈ keyReasonRegions q cell tree J (datum b) addresses choice parts,
      ∀ ε > 0, r.Mem v (tests (fun _ => 0) ε)) :
    TreeRowConditions.ReasonChecks W K b (layout₀).relationRow ((W).reason K b) := by
  have own := paperDatum_at_native l w D same K b
  have src : KeyColumns.Matches (datumColumns (l := l) cell J (datum b)) v (keyOf (layout₀) b.2) := by
    intro c
    change read (cell.pipeMaps (datumKeyColumn l J (datum b) c)) v CellReductionCredit.scalarCoord = _
    rw [read_pipeMaps]
    exact (datumKeyColumn_at l w D same J (datum b) c _).trans
      (congrArg (fun x => c.read (TreeGauge.rowKey (l.decodeWithPins w D same) x)) own)
  have canon : CanonicalKey (keyOf (layout₀) b.2) := by
    have h := datumKey_canonical l w D same J (datum b)
    rw [own] at h
    exact h
  have dict : ∀ i, KeyColumns.Matches (q.columnMap l cell i) v ((keys₀).dictionary i) :=
    fun i c => q.columnMap_at l cell v D same i c
  have dictCanon : ∀ i, CanonicalKey ((keys₀).dictionary i) := fun i =>
    (q.dictionary i).canonical l w D same (datumKey_canonical l w D same)
  have checked := keyChecks_of_mem p tree v w D same keys₀ raw rfl rows K b choice parts
    addresses (datumColumns (l := l) cell J (datum b)) (q.columnMap l cell) src canon dict dictCanon
    (fun j => (packedRow_paper l w D same p tree v keys₀ rows K b j).symm) pass
  change TreeRowConditions.ReasonChecks W K b (layout₀).relationRow ((rows).reason K b)
  rw [z.keyReason w m v D same keys₀ raw K b choice parts tag]
  exact .key checked

theorem leafReasonChecks (partsPass : (z.partCertificate tree).witness) (equal : partsPass.val = v)
    (conj : Bool) (source : NativeVar shift J) (parts : Parts p.slaved)
    (tag : z.reason J (datum b) = .leaf conj source parts)
    (pass : (leafRegion (P := P) p J (datum b) source conj parts).Mem v (tests (fun _ => 0) 1)) :
    TreeRowConditions.ReasonChecks W K b (layout₀).relationRow ((W).reason K b) := by
  let part : (z.partCertificate tree).witness := ⟨v, equal ▸ partsPass.property⟩
  let source₀ := (datum).symm source
  have tag₀ : z.reason J (datum b) = .leaf conj (datum source₀) parts := by
    simpa only [source₀, Equiv.apply_symm_apply] using tag
  have pass₀ : (leafRegion (P := P) p J (datum b) (datum source₀) conj parts).Mem
      v (tests (fun _ => 0) 1) := by
    simpa only [source₀, Equiv.apply_symm_apply] using pass
  have checked := leafChecks_of_mem z tree part w D same keys₀ raw rows K b source₀ conj parts tag₀
    (fun j => (packedRow_paper l w D same p tree v keys₀ rows K b j).symm) pass₀
  change TreeRowConditions.ReasonChecks W K b (layout₀).relationRow ((rows).reason K b)
  rw [z.leafReason w m v D same keys₀ raw K b conj source₀ parts tag₀]
  exact .leaf checked

theorem unusedReasonChecks (partsPass : (z.partCertificate tree).witness) (equal : partsPass.val = v)
    (tag : z.reason J (datum b) = .unused)
    (pass : ∀ r ∈ unusedRegions p cell tree J (datum b), ∀ ε > 0, r.Mem v (tests (fun _ => 0) ε)) :
    TreeRowConditions.ReasonChecks W K b (layout₀).relationRow ((W).reason K b) := by
  let part : (z.partCertificate tree).witness := ⟨v, equal ▸ partsPass.property⟩
  have checked := unusedChecks_of_mem z cell tree part D same keys₀ m K b tag pass
  change TreeRowConditions.ReasonChecks W K b (layout₀).relationRow ((rows).reason K b)
  rw [z.unusedReason w m v D same keys₀ raw K b tag]
  exact .unused checked

end
end AlpogeBuckmaster.Translation.TreeRowNative
