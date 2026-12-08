import Auxiliary.TreeRowReasonSplit
import PaperDefinitions

namespace AlpogeBuckmaster.Translation.TreeRowReason
open Breakdown.CellCert.CellCoordinates (SkeletonKey)
noncomputable section

inductive KeyField where
  | kind
  | mode
  | radial
  | level
  | lower
  | upper
  | component
  | degree
  | test (row power : ℕ)

private def sideField (tag : ℝ) (n : ℤ) (radial : Bool) (level lower upper : ℝ)
    (test : ℕ → ℕ → ℝ) (component : Nat) (degree : ℕ) : KeyField → ℝ
  | .kind => tag
  | .mode => n
  | .radial => if radial then 1 else 0
  | .level => level
  | .lower => lower
  | .upper => upper
  | .component => component
  | .degree => degree
  | .test d i => test d i

/-- One field distinguishes two dictionary entries. A test table can be
distinguished by giving the address of one differing coefficient. -/
def KeyField.read (f : KeyField) : SkeletonKey → ℝ
  | .velocity n rad lev lo hi t a d => sideField 0 n rad lev lo hi t a.val d f
  | .gradient n rad lev lo hi t a d => sideField 1 n rad lev lo hi t a.val d f
  | .pressure n rad lev lo hi t d => sideField 2 n rad lev lo hi t 0 d f
  | .corner n p a => match f with
    | .kind => 3
    | .mode => n
    | .lower => p.1
    | .level => p.2
    | .component => a.val
    | _ => 0
  | .stream p => match f with
    | .kind => 4
    | .lower => p.1
    | .level => p.2
    | _ => 0
  | .private_ => match f with
    | .kind => 5
    | _ => 0

def DictionaryChecks (dictionary : Fin keys → SkeletonKey) : Prop :=
  ∀ i j, i ≠ j → ∃ f : KeyField, TileNonzeroCheck (f.read (dictionary i) - f.read (dictionary j))

theorem DictionaryChecks.injective {dictionary : Fin keys → SkeletonKey}
    (checks : DictionaryChecks dictionary) : Function.Injective dictionary := by
  intro i j equal
  by_contra distinct
  obtain ⟨f, check⟩ := checks i j distinct
  exact check.ne_zero (sub_eq_zero.mpr (congrArg f.read equal))

end
end AlpogeBuckmaster.Translation.TreeRowReason
