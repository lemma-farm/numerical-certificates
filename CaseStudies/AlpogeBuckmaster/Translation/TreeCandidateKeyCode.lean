import Translation.TreeCandidateKeySources
import Translation.TreeRowReasonDictionary

namespace AlpogeBuckmaster.Translation.TreeCandidate.Static
open Breakdown.CellCert.CellCoordinates
open private sideField from Translation.TreeRowReasonDictionary
noncomputable section

/-- The coefficients of a physical face test are determined by its interval.
These eight columns suffice to compare every native skeleton key. -/
inductive KeyColumn where
  | kind | mode | radial | level | lower | upper | component | degree
  deriving DecidableEq

def KeyColumn.field : KeyColumn → TreeRowReason.KeyField
  | .kind => .kind
  | .mode => .mode
  | .radial => .radial
  | .level => .level
  | .lower => .lower
  | .upper => .upper
  | .component => .component
  | .degree => .degree

def KeyColumn.read (c : KeyColumn) (q : SkeletonKey) : ℝ := c.field.read q

def CanonicalKey : SkeletonKey → Prop
  | .velocity _ _ _ lo hi t _ _ => t = CellCalculusLayout.intervalCoef lo hi
  | .gradient _ _ _ lo hi t _ _ => t = CellCalculusLayout.intervalCoef lo hi
  | .pressure _ _ _ lo hi t _ => t = CellCalculusLayout.intervalCoef lo hi
  | _ => True

private theorem flag_inj (b c : Bool) :
    (if b then (1 : ℝ) else 0) = (if c then 1 else 0) ↔ b = c := by
  cases b <;> cases c <;> norm_num

theorem canonicalKey_ext {x y : SkeletonKey} (hx : CanonicalKey x) (hy : CanonicalKey y)
    (cols : ∀ c : KeyColumn, c.read x = c.read y) : x = y := by
  have k := cols .kind
  have n := cols .mode
  have r := cols .radial
  have l := cols .level
  have a := cols .lower
  have b := cols .upper
  have c := cols .component
  have d := cols .degree
  clear cols
  cases x <;> cases y <;> norm_num [KeyColumn.read, KeyColumn.field, TreeRowReason.KeyField.read, sideField] at k
  all_goals
    simp only [KeyColumn.read, KeyColumn.field, TreeRowReason.KeyField.read, sideField, CanonicalKey,
      flag_inj, Int.cast_inj, Nat.cast_inj, Fin.val_inj] at * <;> subst_vars <;> first | rfl | congr 1 <;> exact Prod.ext a l

end
end AlpogeBuckmaster.Translation.TreeCandidate.Static
