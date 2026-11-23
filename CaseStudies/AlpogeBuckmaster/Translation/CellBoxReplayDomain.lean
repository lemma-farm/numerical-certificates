import Certificate.CellBoxReplayDomain
import Translation.CellCover
import Auxiliary.ModeCover
import Batteries.Tactic.OpenPrivate

namespace AlpogeBuckmaster.Translation.CellBoxReplay

open NumericalCertificates Breakdown.CellCert.CellAnalysis
open TensorMap (pairMaps_eval pipeMaps_eval)
open private clampWithWalls from Certificate.CellBoxReplayDomain
open private min_formula max_formula from Translation.CellCover

noncomputable section

def testArgs (ε : ℝ) (p : ℝ × ℝ) : Tuple Tensor Inputs :=
  ModeCover.scalarArgs [ε,p.1,p.2]

theorem premise_mem (w : Tensor P) (ε : ℝ) (p : ℝ × ℝ) :
    (premise (P := P)).Mem w (testArgs ε p) ↔ 0 < ε :=
  ⟨fun h => h.1 (fun i => Fin.elim0 i), fun h => ⟨fun _ => h, trivial⟩⟩

private theorem clampWithWalls_eval (K : Fin n) (w : Tensor P) (table : Tensor (CellMesh.Data n))
    (p : ℝ × ℝ) :
    let box := CellMesh.decodeBox table K
    (clampWithWalls K).eval (.cons w (.cons table (ModeCover.scalarArgs [p.1,p.2]))) =
      .cons w (ModeCover.scalarArgs [min box.r₂ (max box.r₁ p.1), min box.z₂ (max box.z₁ p.2)]) := by
  let env : Tuple Tensor [P,CellMesh.Data n,R0,R0] :=
    .cons w (.cons table (ModeCover.scalarArgs [p.1,p.2]))
  let read (i : Fin 4) := (CellRows.endpoint (.next .here : Slot [P,CellMesh.Data n,R0,R0] _) (CellMesh.wall K i)).eval env
  have read_eq (i : Fin 4) (a : Coord []) : read i a = CellMesh.readWall table (CellMesh.wall K i) :=
    CellRows.endpoint_eval _ _ _ _
  let mx (a b : ℝ) := (a+b+Real.sqrt ((a-b)^2))/2
  let mn (a b : ℝ) := (a+b-Real.sqrt ((a-b)^2))/2
  let value (lo hi : Fin 4) (x : ℝ) :=
    ∑ a : Coord [], ∑ b : Coord [], ∑ _ : Coord [], mn (read hi b) (mx (read lo a) x)
  change Tuple.cons w (.cons (a := R0) (fun _ => value 0 1 p.1)
    (.cons (a := R0) (fun _ => value 2 3 p.2) .nil)) = _
  simp [value, read_eq, mx, mn, max_formula, min_formula, CellMesh.decodeBox, Coord, ModeCover.scalarArgs]

theorem clampPoint_eval_clamped (walls : TensorMap [P] [CellMesh.Data n])
    (K : Fin n) (w : Tensor P) (ε : ℝ) (p : ℝ × ℝ) :
    let box := CellMesh.decodeBox ((walls.eval (.cons w .nil)).get .here) K
    (clampPoint walls K).eval (.cons w (testArgs ε p)) =
      .cons w (ModeCover.scalarArgs [min box.r₂ (max box.r₁ p.1), min box.z₂ (max box.z₁ p.2)]) := by
  simp only [clampPoint, pipeMaps_eval, pairMaps_eval]
  let t := walls.eval (.cons w .nil)
  have ht : t = .cons (t.get .here) .nil := by
    cases t with | cons v tail => cases tail; rfl
  change (clampWithWalls K).eval (.cons w (t.append (ModeCover.scalarArgs [p.1,p.2]))) = _
  conv_lhs => rw [ht]
  exact clampWithWalls_eval K w (t.get .here) p

/-- Every point in the paper's closed rectangle is an exact seed for itself. -/
theorem clampPoint_eval (walls : TensorMap [P] [CellMesh.Data n])
    (K : Fin n) (w : Tensor P) (ε : ℝ) (p : ℝ × ℝ)
    (hp : p ∈ (CellMesh.decodeBox ((walls.eval (.cons w .nil)).get .here) K).rect) :
    (clampPoint walls K).eval (.cons w (testArgs ε p)) =
      .cons w (ModeCover.scalarArgs [p.1,p.2]) := by
  rw [clampPoint_eval_clamped]
  rw [max_eq_right hp.1.1, max_eq_right hp.2.1, min_eq_right hp.1.2, min_eq_right hp.2.2]

end
end AlpogeBuckmaster.Translation.CellBoxReplay
