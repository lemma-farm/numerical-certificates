import Certificate.TreeRowReasonNormalRanks
import Auxiliary.RealNodeTables

namespace AlpogeBuckmaster.Translation.TreeRowReason
open NumericalCertificates RealNode
noncomputable section

private def rankArgs (rank active : Tensor (Flags n)) (target : ℤ) :
    Tuple Tensor [Flags n, Flags n, ⟨.int,[]⟩] := .cons rank (.cons active (.cons (fun _ => target) .nil))

def RankChecks (rank active : Tensor (Flags n)) (target : ℤ) : Prop :=
  ∀ i : Fin n,
    let out := (rankResiduals n).eval (rankArgs rank active target)
    0 < out.get .here (vecCoord i) ∧ 0 < out.get (.next .here) (vecCoord i)

private theorem rank_eval (rank active : Tensor (Flags n)) (target : ℤ) (i : Fin n) :
    ((rankResiduals n).eval (rankArgs rank active target)).get .here (vecCoord i) =
      ((target - rank (vecCoord i) : ℤ) : ℝ) := by
  change (∑ u : Coord [n], ∑ _ : Coord [], (↑(target-rank u) : ℝ) * gate i (u 0)) = _
  rw [sumVector]
  have scalar (r : ℝ) : (∑ _ : Coord [], r) = r := by simp [Coord]
  simp only [scalar]
  change (∑ j : Fin n, (↑(target-rank (vecCoord j)) : ℝ) * gate i j) = _
  simp [gate_eq, mul_ite]

private theorem active_eval (rank active : Tensor (Flags n)) (target : ℤ) (i : Fin n) :
    ((rankResiduals n).eval (rankArgs rank active target)).get (.next .here) (vecCoord i) =
      (active (vecCoord i) : ℝ) := by
  change (∑ u : Coord [n], (active u : ℝ) * gate i (u 0)) = _
  rw [sumVector]
  change (∑ j : Fin n, (active (vecCoord j) : ℝ) * gate i j) = _
  simp [gate_eq, mul_ite]

theorem RankChecks.at {rank active : Tensor (Flags n)} {target : ℤ} (h : RankChecks rank active target)
    (i : Fin n) : rank (vecCoord i) < target ∧ 0 < active (vecCoord i) := by
  have hi := h i
  dsimp only at hi
  rw [rank_eval, active_eval] at hi
  constructor
  · exact sub_pos.mp (by exact_mod_cast hi.1)
  · exact_mod_cast hi.2

end
end AlpogeBuckmaster.Translation.TreeRowReason
