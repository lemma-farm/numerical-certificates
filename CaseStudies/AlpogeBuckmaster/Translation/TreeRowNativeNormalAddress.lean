import Translation.TreeRowNativeNormalFace
import Translation.TreeRowNativeChecks

namespace AlpogeBuckmaster.Translation.TreeRowNative

open NumericalCertificates RealNode Breakdown.CertCell CellCalculus
open Breakdown.CellCert.CellFormula
open TreeCandidate.Program CellReductionCredit
open CellCalculusRecord (FiniteLayout NativeVar)
noncomputable section

private abbrev nativeLayout (shift : RowShift.Layout n) (K : Fin n) (a : NativeVar shift K) :=
  CellCalculusLayout.layout shift (fun _ => 0) K a.1.1

/-- Discrete addresses of a normal row's physical face test and velocity source rows. -/
structure NormalAddress (shift : RowShift.Layout n) (K : Fin n) (a : NativeVar shift K) where
  mode : (nativeLayout shift K a).modes
  side : Fin (nativeLayout shift K a).segCount
  degree : Fin ((nativeLayout shift K a).degSide+1)

variable {shift : RowShift.Layout n} {K : Fin n} {a : NativeVar shift K}
variable {l : FiniteLayout Q shift k} {p : TreeCandidate.Static.Plan l}

def NormalAddress.tag (f : NormalAddress shift K a) : Fin 4 :=
  CellCalculusLayout.sideTag (shift.mesh.cells K).axis f.side

def NormalAddress.radial (f : NormalAddress shift K a) : Bool := decide (f.tag.val < 2)

def NormalAddress.corner (f : NormalAddress shift K a) (e : Fin 2) (c : Fin 3) :
    Option (NativeVar shift K) :=
  ((nativeLayout shift K a).segEnd f.side e).map fun i => ⟨a.1,CellDatum.cornerVelocity f.mode i c⟩

def NormalAddress.velocity (f : NormalAddress shift K a) (d : Fin ((nativeLayout shift K a).degSide+2))
    (c : Fin 3) : NativeVar shift K :=
  ⟨a.1, CellDatum.sideVelocity f.mode f.side c d⟩

def NormalAddress.rows (f : NormalAddress shift K a)
    (h : terms ≤ (nativeLayout shift K a).degSide+2) : NormalRows shift K terms :=
  let c : Fin 3 := if f.radial then 2 else 0
  { wanted := a
    degZero := f.velocity f.degree.castSucc 0
    degOne := f.velocity f.degree.castSucc 1
    right := f.corner 1 c
    left := f.corner 0 c
    vel := fun i => f.velocity (i.castLE h) c }

/-- Every degree and moment source component is checked, including endpoint corners when present. -/
def NormalAddress.rankRegions (f : NormalAddress shift K a)
    (h : terms ≤ (nativeLayout shift K a).degSide+2) (z : Plan p) (tree : Values P p.Data) :
    List (Region P (Tests p.width)) :=
  z.availabilityRegion tree K a (f.velocity f.degree.castSucc) ::
    ((List.finRange terms).map (fun i => z.availabilityRegion tree K a (f.velocity (i.castLE h))) ++
      (List.finRange 2).filterMap fun e =>
        ((nativeLayout shift K a).segEnd f.side e).map fun i =>
          z.availabilityRegion tree K a (fun c => ⟨a.1,CellDatum.cornerVelocity f.mode i c⟩))

def Plan.nativeAvailable (z : Plan p) (a b : NativeVar shift K) : Prop :=
  z.rank K b < z.rank K a ∧ (z.reason K b).active = true

theorem NormalAddress.ranks_of_passes (f : NormalAddress shift K a)
    (h : terms ≤ (nativeLayout shift K a).degSide+2) (z : Plan p) (tree : Values P p.Data) (v : Tensor P)
    (pass : ∀ r ∈ f.rankRegions h z tree, r.Mem v (tests (fun _ => 0) 1)) :
    (∀ c, z.nativeAvailable a (f.velocity f.degree.castSucc c)) ∧
    (∀ (i : Fin terms) c, z.nativeAvailable a (f.velocity (i.castLE h) c)) ∧
    (∀ (e : Fin 2) c b, f.corner e c = some b → z.nativeAvailable a b) := by
  refine ⟨?_,?_,?_⟩
  · intro c
    exact z.availability_of_mem tree K a _ v (pass _ List.mem_cons_self) c
  · intro i c
    apply z.availability_of_mem tree K a _ v _ c
    apply pass
    exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩))
  · intro e c b found
    unfold NormalAddress.corner at found
    obtain ⟨i, hi, eq⟩ := Option.map_eq_some_iff.mp found
    subst b
    apply z.availability_of_mem tree K a (fun j => ⟨a.1,CellDatum.cornerVelocity f.mode i j⟩) v _ c
    apply pass
    apply List.mem_cons_of_mem
    apply List.mem_append_right
    apply List.mem_filterMap.mpr
    exact ⟨e,List.mem_finRange _,by rw [hi]; rfl⟩

end
end AlpogeBuckmaster.Translation.TreeRowNative
