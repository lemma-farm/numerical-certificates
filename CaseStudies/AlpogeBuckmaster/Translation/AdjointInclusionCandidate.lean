import Certificate.AdjointInclusionCandidate
import Translation.CertificateScalarsLocal
import Translation.ShiftDomain
import Auxiliary.PotentialLayout
import Translation.AppendBlock

namespace AlpogeBuckmaster.Translation.AdjointInclusionCandidate

open NumericalCertificates RealNode Breakdown
open PotentialEntry (read)
open ShiftEnclosure (packedEntry)
open private common args from Certificate.AdjointInclusionCandidate
open private one from Translation.AppendBlock
noncomputable section

private def scalarCoord : Coord [] := fun i => Fin.elim0 i

/-- These identities authenticate the three decoded charges and the error
vector from the certified componentwise pairing caps. -/
structure Matches (s : ShiftEnclosure.Layout) (l : Layout P s) (w : Tensor P)
    (d : ExtendedCertificateData (count s)) (cap : Fin (count s) → Fin (count s) → ℝ) : Prop where
  active : d.adjointSet = ShiftEnclosure.adjoints s
  pairs : ∀ i j, read (l.pairs j) w (vecCoord i) = cap i j
  quadratic : ∀ j, read (l.quadratic j) w scalarCoord = d.adjointQuad j
  defect : ∀ j, read (l.defect j) w scalarCoord = d.adjointDefect j
  offset : ∀ j ∈ d.adjointSet, read (l.offset j) w scalarCoord = d.adjointOffset j
  scale : ∀ j, packedEntry (read l.shift w) (ShiftEnclosure.offScale s) j.val = d.scale j
  radius : ∀ j, packedEntry (read l.shift w) (ShiftEnclosure.offRadius s) j.val = d.radius j
  size : packedEntry (read l.shift w) 0 ScalarField.sizeBound.column = d.sizeBound
  multiplier : packedEntry (read l.shift w) 0 ScalarField.multiplierWeight.column = d.multiplierWeight

private theorem scalar_eval (v : TensorMap [P] [R0]) (w : Tensor P) :
    v.eval (.cons w .nil) = .cons (fun _ => read v w scalarCoord) .nil := by
  rw [one (v.eval (.cons w .nil))]
  congr 1
  funext o
  exact congrArg (read v w) (funext fun i => Fin.elim0 i)

private theorem common_eval (s : ShiftEnclosure.Layout) (j : Fin (count s))
    (w : Tensor (ShiftEnclosure.Data s)) :
    (common s j).eval (.cons w .nil) =
      .cons (fun _ => packedEntry w (ShiftEnclosure.offScale s) j.val)
        (.cons (fun _ => packedEntry w (ShiftEnclosure.offRadius s) j.val)
          (.cons (fun _ => packedEntry w 0 ScalarField.sizeBound.column)
            (.cons (fun _ => packedEntry w 0 ScalarField.multiplierWeight.column) .nil))) := by
  let env : Tuple Tensor [ShiftEnclosure.Data s] := .cons w .nil
  let get (a : ℕ) := (ShiftEnclosure.readAt (.here : Slot [ShiftEnclosure.Data s] _) a).eval env
  have get_eq (a b : ℕ) : get (a+b) = fun _ => packedEntry w a b := by
    funext o
    have h : get (a+b) o = packedEntry w 0 (a+b) :=
      ShiftEnclosure.readAt_eval (.here : Slot [ShiftEnclosure.Data s] _) (a+b) env o
    exact h.trans (by unfold packedEntry; rw [Nat.zero_add])
  change Tuple.cons (get (ShiftEnclosure.offScale s + j.val)) (.cons (get (ShiftEnclosure.offRadius s + j.val))
    (.cons (get ScalarField.sizeBound.column) (.cons (get ScalarField.multiplierWeight.column) .nil))) = _
  rw [get_eq (ShiftEnclosure.offScale s) j.val, get_eq (ShiftEnclosure.offRadius s) j.val,
    show get ScalarField.sizeBound.column = _ by simpa only [Nat.zero_add] using get_eq 0 ScalarField.sizeBound.column,
    show get ScalarField.multiplierWeight.column = _ by simpa only [Nat.zero_add] using get_eq 0 ScalarField.multiplierWeight.column]

private theorem args_eval (s : ShiftEnclosure.Layout) (l : Layout P s) (w : Tensor P)
    (d : ExtendedCertificateData (count s)) (cap : Fin (count s) → Fin (count s) → ℝ)
    (h : Matches s l w d cap) (j : Fin (count s)) (hj : j ∈ d.adjointSet) (ε : ℝ) (rest : Tuple Tensor ts) :
    (args s l j ts).eval (.cons w (.cons (fun _ => ε) rest)) =
      CertificateScalars.adjointInclusionArgsFor d j (fun i => cap i j) ε := by
  have pairs : (l.pairs j).eval (.cons w .nil) = .cons (fun u => cap (u 0) j) .nil := by
    rw [one ((l.pairs j).eval (.cons w .nil))]
    congr 1
    funext u
    have hu : vecCoord (u 0) = u := funext fun i => Fin.cases rfl (fun x => Fin.elim0 x) i
    rw [← hu]
    exact h.pairs (u 0) j
  simp only [args, TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval]
  change (((((((l.pairs j).eval (.cons w .nil)).append ((l.quadratic j).eval (.cons w .nil))).append
    ((l.defect j).eval (.cons w .nil))).append ((l.offset j).eval (.cons w .nil))).append
      ((common s j).eval (l.shift.eval (.cons w .nil)))).append (.cons (a := R0) (fun _ => ε) .nil)) = _
  rw [pairs, scalar_eval, scalar_eval, scalar_eval, one (l.shift.eval _), common_eval,
    h.quadratic j, h.defect j, h.offset j hj]
  erw [h.scale j, h.radius j, h.size, h.multiplier]
  rfl

attribute [local irreducible] Region.Mem

private theorem fold_checks {J : Type} (ids : List J) (r : J → Region P T) (base : Region P T)
    (w : Tensor P) (x : Tuple Tensor T)
    (checks : (ids.foldr (fun j rest => (r j).inter rest) base).Mem w x) :
    base.Mem w x ∧ ∀ j ∈ ids, (r j).Mem w x := by
  induction ids with
  | nil => exact ⟨checks, by simp⟩
  | cons j ids ih =>
    obtain ⟨head,rest⟩ := (Region.inter_mem _ _ _ _).mp checks
    obtain ⟨tail, found⟩ := ih rest
    exact ⟨tail, fun a ha => (List.mem_cons.mp ha).elim (fun eq => eq ▸ head) (found a)⟩

/-- Recover both the original witness and the exact inclusion residuals on the
cap vector returned by the same pairing enclosures. -/
theorem residual_of_witness (s : ShiftEnclosure.Layout) (l : Layout P s) (base : Certificate P (R0 :: ts))
    (w : (extend s l base).witness)
    (d : ExtendedCertificateData (count s)) (cap : Fin (count s) → Fin (count s) → ℝ)
    (h : Matches s l w.val d cap)
    (admit : ∀ ε : ℝ, 0 < ε → ∃ x : Tuple Tensor ts, base.premise.Mem w.val (.cons (fun _ => ε) x)) :
    (∀ x, base.premise.Mem w.val x → base.conclusion.Mem w.val x) ∧
    (∀ j ∈ d.adjointSet, ∀ (ε : ℝ), ε > 0 → allPositive [[]]
      ((CertificateScalars.adjointInclusion (count s)).eval (CertificateScalars.adjointInclusionArgsFor d j (fun i => cap i j) ε))) := by
  constructor
  · intro x hp
    exact (fold_checks _ _ _ w.val x (w.property x hp)).1
  · intro j hj ε hε
    obtain ⟨rest,hp⟩ := admit ε hε
    let x : Tuple Tensor (R0 :: ts) := .cons (fun _ => ε) rest
    have active : s.adjoint j := by
      rw [h.active] at hj
      exact (Finset.mem_filter.mp hj).2
    have member : j ∈ (List.finRange (count s)).filter s.adjoint :=
      List.mem_filter.mpr ⟨List.mem_finRange j, active⟩
    have bound := (fold_checks _ _ _ w.val x (w.property x hp)).2 j member
    unfold row Region.Mem at bound
    rw [TensorMap.pipeMaps_eval, args_eval s l w.val d cap h j hj ε rest] at bound
    exact bound

end
end AlpogeBuckmaster.Translation.AdjointInclusionCandidate
