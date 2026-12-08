import Translation.TreeRowNativeFluxEndpoints

namespace AlpogeBuckmaster.Translation.TreeRowNative

open NumericalCertificates RealNode Breakdown.CertCell Assembly
open Breakdown.CellCert.CellCoordinates (SkeletonKey)
open TreeCandidate.Static TreeCandidate.Program CellReductionCredit
open private dictionaryTest from Translation.TreeRowNative
open private sideField from Translation.TreeRowReasonDictionary
noncomputable section

private def keyColumns : List KeyColumn :=
  [.kind,.mode,.radial,.level,.lower,.upper,.component,.degree]

private def tileColumns (original : KeyColumns P) (lo hi : ScalarMap P) (mode : ℤ) (degree : ℕ) :
    KeyColumns P
  | .mode => constant mode
  | .lower => lo
  | .upper => hi
  | .degree => constant degree
  | c => original c

/-- Check the re-tiled key and the source of its entire canonical test family. -/
def tileKeyRegions (original target test : KeyColumns P) (lo hi : ScalarMap P) (mode : ℤ) (degree : ℕ) :
    List (Region P (Tests width)) :=
  [scalarEqual (test .kind) (original .kind), scalarEqual (test .lower) lo, scalarEqual (test .upper) hi] ++
    keyColumns.map (fun c => scalarEqual (target c) (tileColumns original lo hi mode degree c))

private theorem sideKind (q : SkeletonKey) (side : sideKeyGeom q ≠ none) :
    KeyColumn.kind.read q = 0 ∨ KeyColumn.kind.read q = 1 ∨ KeyColumn.kind.read q = 2 := by
  cases q <;> first
  | exact (side rfl).elim
  | norm_num [KeyColumn.read, KeyColumn.field, TreeRowReason.KeyField.read, sideField]

private theorem sideTest (q : SkeletonKey) (canonical : CanonicalKey q)
    (kind : KeyColumn.kind.read q = 0 ∨ KeyColumn.kind.read q = 1 ∨ KeyColumn.kind.read q = 2) :
    dictionaryTest q = CellCalculusLayout.intervalCoef (KeyColumn.lower.read q) (KeyColumn.upper.read q) := by
  cases q <;> first
  | exact canonical
  | norm_num [KeyColumn.read, KeyColumn.field, TreeRowReason.KeyField.read, sideField] at kind

theorem tileKey_of_regions (original target test : KeyColumns P) (lo hi : ScalarMap P)
    (mode : ℤ) (degree : ℕ) (v : Tensor P) (o q t : SkeletonKey)
    (originMatches : original.Matches v o) (targetMatches : target.Matches v q) (testMatches : test.Matches v t)
    (side : sideKeyGeom o ≠ none) (hq : CanonicalKey q) (ht : CanonicalKey t)
    (pass : ∀ u ∈ tileKeyRegions (width := width) original target test lo hi mode degree,
      ∀ ε > 0, u.Mem v (tests (fun _ => 0) ε)) :
    q = keyWithMode mode (retileKey (scalarAt lo v) (scalarAt hi v) (dictionaryTest t) degree o) := by
  have kind := scalarEqual_of_mem (test .kind) (original .kind) v (pass _ (by simp [tileKeyRegions]))
  rw [testMatches .kind,originMatches .kind] at kind
  have low := scalarEqual_of_mem (test .lower) lo v (pass _ (by simp [tileKeyRegions]))
  have high := scalarEqual_of_mem (test .upper) hi v (pass _ (by simp [tileKeyRegions]))
  rw [testMatches .lower] at low
  rw [testMatches .upper] at high
  have allowed : KeyColumn.kind.read t = 0 ∨ KeyColumn.kind.read t = 1 ∨ KeyColumn.kind.read t = 2 := by
    rw [kind]
    exact sideKind o side
  have coeff := sideTest t ht allowed
  rw [low, high] at coeff
  unfold KeyColumns.Matches at originMatches
  apply canonicalKey_ext hq
  · cases o <;> simp [CanonicalKey,keyWithMode,retileKey,coeff]
  · intro c
    have member : scalarEqual (width := width) (target c) (tileColumns original lo hi mode degree c) ∈
        tileKeyRegions original target test lo hi mode degree := by
      apply List.mem_append_right
      apply List.mem_map.mpr
      exact ⟨c,by cases c <;> simp [keyColumns],rfl⟩
    have checked := scalarEqual_of_mem (target c) (tileColumns original lo hi mode degree c) v (pass _ member)
    rw [targetMatches c] at checked
    refine checked.trans ?_
    cases o <;> first
    | exact (side rfl).elim
    | cases c <;>
        simp [tileColumns, keyWithMode, retileKey, originMatches, constant_eval, KeyColumn.read,
          KeyColumn.field, TreeRowReason.KeyField.read, sideField]

end
end AlpogeBuckmaster.Translation.TreeRowNative
