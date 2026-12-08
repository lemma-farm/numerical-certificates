import Translation.TreeRowNative
import Translation.TreeRowReasonSplit
import Translation.TreeCandidateGaugeProgram
import Translation.CellReductionCreditCover

namespace AlpogeBuckmaster.Translation.TreeRowNative

open NumericalCertificates RealNode Breakdown.CertCell CellCalculus Assembly
open Breakdown.CellCert.CellCoordinates (SkeletonKey)
open TreeCandidate.Program CellReductionCredit TreeRowReason
open private vectorAt vectorAt_eval from Translation.CellReductionCreditCover
open private liftCheck liftCheck_mem reads from Translation.TreeCandidateGaugeProgram
noncomputable section

private def staticPositive (x : ScalarMap P) : Region P (Tests width) :=
  ⟨[[]],static x⟩

private theorem staticPositive_of_mem (x : ScalarMap P) (v : Tensor P) (ε : ℝ)
    (pass : (staticPositive (width := width) x).Mem v (tests (fun _ => 0) ε)) :
    0 < scalarAt x v := by
  unfold staticPositive Region.Mem at pass
  rw [static_eval,scalarAt_eval] at pass
  exact pass.1 scalarCoord

private def widthRegion (lo hi : ScalarMap P) : Region P (Tests width) :=
  fromKernel (ss := [[]]) (static (lo.pairMaps hi)) tileWidth

private theorem width_of_mem (lo hi : ScalarMap P) (v : Tensor P) (ε : ℝ)
    (pass : (widthRegion (width := width) lo hi).Mem v (tests (fun _ => 0) ε)) :
    0 < (tileWidth.eval (.cons (scalar (scalarAt lo v)) (.cons (scalar (scalarAt hi v)) .nil))).get .here
      scalarCoord := by
  rw [widthRegion, kernel_mem, static_eval, TensorMap.pairMaps_eval,
    scalarAt_eval lo v, scalarAt_eval hi v] at pass
  exact pass.1 scalarCoord

private def joinRegion (x y : ScalarMap P) : Region P (Tests width) :=
  liftCheck (ss := [[]]) (.cons x (.cons y .nil)) tileJoin

private theorem join_of_mem (x y : ScalarMap P) (v : Tensor P)
    (pass : ∀ ε > 0, (joinRegion (width := width) x y).Mem v (tests (fun _ => 0) ε)) :
    TileJoinChecks (scalarAt x v) (scalarAt y v) := by
  intro ε he
  have h := pass ε he
  rw [joinRegion, liftCheck_mem] at h
  have eq (f : ScalarMap P) : read f v = scalar (scalarAt f v) :=
    congrArg (fun t : Tuple Tensor [R0] => t.get .here) (scalarAt_eval f v)
  simp only [reads, eq, Tuple.append] at h
  exact h.1 scalarCoord

/-- Check positive tile widths, adjacency, and agreement with the original physical edge. -/
def splitGeometryRegions (a : SplitSources P tiles q r terms) (lo hi : ScalarMap P) :
    List (Region P (Tests width)) :=
  let lower t := vectorAt a.lower t
  let upper t := vectorAt a.upper t
  staticPositive (constant tiles) ::
    ((List.finRange tiles).flatMap fun j =>
      [widthRegion (lower j) (upper j)] ++
      (if j.val = 0 then [joinRegion (lower j) lo] else []) ++
      (if j.val + 1 = tiles then [joinRegion (upper j) hi] else
        (List.finRange tiles).filterMap fun j' =>
          if j.val+1 = j'.val then some (joinRegion (upper j) (lower j')) else none))

theorem splitGeometry_of_passes {D : CellLayerData k C e m} {R : CellCalculusEntry D} {T : TreeEntry D R}
    (t : SplitCode slaved keys) (dictionary : Fin keys → SkeletonKey)
    (part : Fin slaved → T.Slaved) (label : ℤ × ℤ) (key : SkeletonKey)
    (a : SplitSources P t.tiles t.testRows t.testPowers (t.degree+1))
    (lo hi : ScalarMap P) (v : Tensor P)
    (pass : ∀ r ∈ splitGeometryRegions (width := width) a lo hi, ∀ ε > 0, r.Mem v (tests (fun _ => 0) ε)) :
    SplitGeometryChecks (scalarAt lo v) (scalarAt hi v) (t.decode dictionary part label key a v) := by
  let L j := vectorAt a.lower j
  let U j := vectorAt a.upper j
  have left (j : Fin t.tiles) : scalarAt (L j) v = (t.decode dictionary part label key a v).tlo j :=
    vectorAt_eval _ v j
  have right (j : Fin t.tiles) : scalarAt (U j) v = (t.decode dictionary part label key a v).thi j :=
    vectorAt_eval _ v j
  have useTile (j : Fin t.tiles) (r : Region P (Tests width))
      (hr : r ∈ [widthRegion (L j) (U j)] ++
      (if j.val = 0 then [joinRegion (L j) lo] else []) ++
      (if j.val + 1 = t.tiles then [joinRegion (U j) hi] else
        (List.finRange t.tiles).filterMap fun j' =>
          if j.val+1 = j'.val then some (joinRegion (U j) (L j')) else none)) :
      r ∈ splitGeometryRegions a lo hi := by
    unfold splitGeometryRegions
    exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨j,List.mem_finRange _,hr⟩)
  have positive := staticPositive_of_mem (constant (P := P) t.tiles) v 1
    (pass _ (List.mem_cons_self) 1 zero_lt_one)
  rw [constant_eval] at positive
  refine ⟨by exact_mod_cast positive,?_ ,?_ ,?_ ,?_⟩
  · intro j
    rw [←left j, ←right j]
    exact width_of_mem (L j) (U j) v 1 (pass _ (useTile j _ (by simp)) 1 zero_lt_one)
  · intro j j' h
    rw [←right j,←left j']
    apply join_of_mem
    intro ε he
    have hj : j'.val < t.tiles := j'.isLt
    have notLast : j.val+1 ≠ t.tiles := by omega
    apply pass _ (useTile j _ ?_) ε he
    apply List.mem_append_right
    rw [ite_eq_right notLast]
    exact List.mem_filterMap.mpr ⟨j',List.mem_finRange _,by simp [h]⟩
  · intro j h
    rw [←left j]
    apply join_of_mem
    intro ε he
    apply pass _ (useTile j _ ?_) ε he
    apply List.mem_append_left
    apply List.mem_append_right
    rw [ite_eq_left h]
    exact List.mem_singleton_self _
  · intro j h
    rw [←right j]
    apply join_of_mem
    intro ε he
    apply pass _ (useTile j _ ?_) ε he
    apply List.mem_append_right
    change j.val + 1 = t.tiles at h
    rw [ite_eq_left h]
    exact List.mem_singleton_self _

end
end AlpogeBuckmaster.Translation.TreeRowNative
