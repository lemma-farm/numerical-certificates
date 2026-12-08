import Translation.TreeCandidateGlobalProgram
import Translation.TreeGaugePressureViews
import Translation.TreeRowNative

namespace AlpogeBuckmaster.Translation.TreeRowNative.Plan
open NumericalCertificates RealNode ComplexNode Breakdown.CertCell
open TreeCandidate TreeCandidate.Program
open Packed (GlobalScalars)
open TreeGauge (EntriesVanish)
open TreeRowConditions (GlobalPasses)
open CellCalculusRecord (FiniteLayout)
open private zeroCheck zeroCheck_pass guard from Translation.TreeCandidateGaugeProgram
open private castComplex castComplex_at from Translation.TreeGaugePressureViews
open private pair_eta from Translation.TreeCandidate
noncomputable section

variable {n k : ℕ} {Q : TensorTy} {shift : RowShift.Layout n}
variable {l : FiniteLayout Q shift k} {p : Static.Plan l} (z : TreeRowNative.Plan p)

private def staticGlobal (tree : Values P p.Data) : Values P (Mat p.width p.width) :=
  tree.pipeMaps (Packed.realMatrix (Packed.fieldOffset 0 p.compiler.sharedFields 1))

private def staticFree (tree : Values P p.Data) : Values P (Mat p.slaved p.free) :=
  tree.pipeMaps (Packed.realMatrix (Packed.fieldOffset 0 p.compiler.sharedFields 3))

private def freeCheck (tree : Values P p.Data) : Region P (Tests p.width) :=
  zeroCheck ((staticFree tree).pipeMaps castComplex)

private def globalCheck (tree : Values P p.Data) (a : GlobalScalars P) :
    Region P (Tests p.width) :=
  let κ : Fin k → Fin p.width := fun i => finSumFinEquiv (.inl (z.kappa i))
  let ζ : Fin k → Fin p.width := fun i => finSumFinEquiv (.inr (z.zeta i))
  let sources := collect (.cons (staticGlobal tree)
    (.cons (tree.pipeMaps (Packed.intVector (fun i => (κ i).val)))
      (.cons (tree.pipeMaps (Packed.intVector (fun i => (ζ i).val)))
        (.cons a.coercivity (.cons a.multiplierWeight (.cons a.pinWeight (.cons a.error .nil)))))))
  fromKernel (ss := [[]]) ((static sources).pairMaps (vector.pairMaps slack))
    (TreeRowConditions.globalResidual k p.width)

private def kappaGuard : Bool :=
  (List.finRange k).all (fun i => (p.evalCell (z.kappa i)).isNone && p.evalKappa (z.kappa i) == some i)

def globalRegions (tree : Values P p.Data) (a : GlobalScalars P) : List (Region P (Tests p.width)) :=
  [z.globalCheck tree a, freeCheck tree, guard z.kappaGuard]

/-- The global comparison, free map and multiplier addresses use the static
signed-tree dimensions and shared numeric views. -/
def globalCertificate (tree : Values P p.Data) (a : GlobalScalars P) :
    Certificate P (Tests p.width) :=
  Program.certificate (z.globalRegions tree a)

variable (w : Tensor Q) (D : CellLayerData k C nE nM) (same : l.toLayout.mesh w = D.mesh)
variable (keys : p.KeyValues)

set_option maxHeartbeats 800000 in
private theorem globalCheck_eq (tree : Values P p.Data) (a : GlobalScalars P) :
    z.globalCheck tree a =
      Packed.globalCheck (p.realize w D same keys) (p.codes w D same keys) tree z.kappa z.zeta a := rfl

set_option maxHeartbeats 800000 in
theorem global_of_witness (tree : Values P p.Data) (a : GlobalScalars P)
    (v : (z.globalCertificate tree a).witness) :
    GlobalPasses
      (Packed.tables (p.realize w D same keys) (p.codes w D same keys) (read tree v.val)).global
      (fun i => finSumFinEquiv (.inl (z.kappa i))) (fun i => finSumFinEquiv (.inr (z.zeta i)))
      (Packed.scalarValue a.coercivity v.val) (Packed.scalarValue a.multiplierWeight v.val)
      (Packed.scalarValue a.pinWeight v.val) (Packed.scalarValue a.error v.val) := by
  have checked (x : Fin p.width → ℝ) (ε : ℝ) (positive : 0 < ε) :
      (Packed.globalCheck (p.realize w D same keys) (p.codes w D same keys) tree z.kappa z.zeta a).Mem
        v.val (tests x ε) := by
    rw [← z.globalCheck_eq w D same keys tree a]
    exact witness_mem _ v _ (by simp only [globalRegions, List.mem_cons, true_or]) x ε positive
  exact Packed.globalPass_of_mem (p.realize w D same keys) (p.codes w D same keys)
    tree z.kappa z.zeta a v.val checked

set_option maxHeartbeats 800000 in
theorem free_of_witness (tree : Values P p.Data) (a : GlobalScalars P)
    (v : (z.globalCertificate tree a).witness) :
    EntriesVanish (fun o =>
      ((Packed.tables (p.realize w D same keys) (p.codes w D same keys) (read tree v.val)).freeMap o : ℂ)) := by
  have check := zeroCheck_pass ((staticFree tree).pipeMaps castComplex) v.val
    (fun ε positive => witness_mem _ v (freeCheck tree)
      (by simp only [globalRegions, List.mem_cons, true_or, or_true]) (fun _ => 0) ε positive)
  have eq : read ((staticFree tree).pipeMaps castComplex) v.val =
      fun o => ((Packed.tables (p.realize w D same keys) (p.codes w D same keys)
        (read tree v.val)).freeMap o : ℂ) := by
    rw [read_pipeMaps]
    funext o
    rw [← pair_eta o]
    exact (castComplex_at (read (staticFree tree) v.val) (o 0) (o 1)).trans
      (congrArg (fun x : ℝ => (x : ℂ))
        (congrFun (read_pipeMaps tree (Packed.realMatrix (Packed.fieldOffset 0 p.compiler.sharedFields 3))
          v.val) (pairCoord (o 0) (o 1))))
  exact eq ▸ check

set_option maxHeartbeats 550000 in
theorem kappa_of_witness (tree : Values P p.Data) (a : GlobalScalars P)
    (v : (z.globalCertificate tree a).witness) (i : Fin k) :
    ((p.realize w D same keys).evalCell (z.kappa i)).isNone = true ∧
      (p.realize w D same keys).evalKappa (z.kappa i) = some i := by
  have h := witness_mem _ v _ (show guard z.kappaGuard ∈ z.globalRegions tree a by simp [globalRegions])
    (fun _ => 0) 1 zero_lt_one
  have pass : z.kappaGuard = true := by
    by_contra bad
    have falseGuard : z.kappaGuard = false := Bool.eq_false_iff.mpr bad
    rw [falseGuard] at h
    change (∀ _ : Coord [], (0 : ℝ) < 0) ∧ True at h
    exact (lt_irrefl (0 : ℝ)) (h.1 (fun j => Fin.elim0 j))
  have atIndex := List.all_eq_true.mp pass i (List.mem_finRange i)
  rw [Bool.and_eq_true, beq_iff_eq] at atIndex
  refine ⟨?_, atIndex.2⟩
  cases D with
  | mk cert pieces bounds given givenHess givenLabels azimuthOrder mesh rows model modelErrors charges
      pinValues actuatorValues coercivity formCoercivity pinWeight =>
    dsimp at same
    subst mesh
    have eq : p.evalCell (z.kappa i) = none := Option.isNone_iff_eq_none.mp atIndex.1
    change ((p.evalCell (z.kappa i)).map _).isNone = true
    rw [eq]
    rfl

end
end AlpogeBuckmaster.Translation.TreeRowNative.Plan
