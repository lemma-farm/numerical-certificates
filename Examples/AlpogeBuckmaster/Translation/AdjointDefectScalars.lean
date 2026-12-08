import Certificate.AdjointDefectScalars
import Auxiliary.AdjointDefectBounds
import Auxiliary.ComplexCoordinates
import Auxiliary.PotentialLayout
import Auxiliary.ShiftMesh
import Translation.AppendBlock

namespace AlpogeBuckmaster.Translation.AdjointDefectScalars
open NumericalCertificates RealNode Breakdown Breakdown.AdjointDefect Breakdown.CertCell
open ComplexNode.CoordinateEvaluation
open PotentialEntry (read read_pipe)
open private one from Translation.AppendBlock

noncomputable section

def cap (l : Layout P k) (w : Tensor P) (j : Fin k) (c : Cap) : ℝ :=
  read l.caps w (pairCoord j c.column)

def coordBound (l : Layout P k) (w : Tensor P) (j i : Fin k) : ℝ :=
  read l.coordinates w (pairCoord j i)

def freeWeight (l : Layout P k) (w : Tensor P) (j i : Fin k) : ℝ :=
  read l.weights w (pairCoord j i)

def dualBound (l : Layout P k) (w : Tensor P) (j i : Fin k) : ℝ :=
  read l.duals w (pairCoord j i)

def centreNumbers (l : Layout P k) (w : Tensor P) (j : Fin k) : PotentialNumbers :=
  ⟨cap l w j .theta, cap l w j .phiGrad, cap l w j .flux, cap l w j .remainder⟩

/-- Install the final defect limit from the slot used in the total-row check. -/
def withTotals (l : Layout P k) (w : Tensor P) (D : CellLayerData k C nE nM) :
    CellLayerData k C nE nM :=
  { D with cert := { D.cert with adjointDefect := fun j => cap l w j .total } }

private theorem rowMap_read (M : Tensor (Mat rows cols)) (j : Fin rows) (u : Coord [cols]) :
    read (rowMap j) M u = M (pairCoord j (u 0)) := by
  change (∑ a : Coord [rows,cols], M a * (gate j (a 0) : ℝ) * (gate (u 0) (a 1) : ℝ)) = _
  rw [sumMatrix]
  let i : Fin cols := u 0
  change (∑ r : Fin rows, ∑ c : Fin cols,
    M (pairCoord r c) * (gate j r : ℝ) * (gate i c : ℝ)) = M (pairCoord j i)
  simp_rw [sum_gate]

private theorem scalarAt_read (v : Tensor (Vec cols)) (i : Fin cols) (o : Coord []) :
    read (scalarAt i) v o = v (vecCoord i) := by
  change (ShiftEnclosure.readAt (.here : Slot [Vec cols] _) i.val).eval (.cons v .nil) o = _
  rw [ShiftEnclosure.readAt_eval]
  simp only [Tuple.get, ShiftEnclosure.packedEntry, Nat.zero_add, dite_eq_left i.isLt]

private theorem capMap_read (l : Layout P k) (w : Tensor P) (j : Fin k) (c : Cap) (o : Coord []) :
    read (capMap l j c) w o = cap l w j c := by
  simp only [capMap, read_pipe, scalarAt_read, rowMap_read, cap]
  rfl

theorem capMap_eval (l : Layout P k) (w : Tensor P) (j : Fin k) (c : Cap) :
    (capMap l j c).eval (.cons w .nil) = .cons (fun _ => cap l w j c) .nil := by
  rw [one ((capMap l j c).eval (.cons w .nil))]
  exact congrArg (fun a : Tensor R0 => Tuple.cons a .nil) (funext (capMap_read l w j c))

theorem coordinateMap_eval (l : Layout P k) (w : Tensor P) (j : Fin k) :
    (coordinateMap l j).eval (.cons w .nil) =
      .cons (fun u => coordBound l w j (u 0)) .nil := by
  rw [one ((coordinateMap l j).eval (.cons w .nil))]
  refine congrArg (fun a : Tensor (Vec k) => Tuple.cons a .nil) (funext fun u => ?_)
  change read (coordinateMap l j) w u = coordBound l w j (u 0)
  simp only [coordinateMap, read_pipe, rowMap_read, coordBound]

theorem weightMap_eval (l : Layout P k) (w : Tensor P) (j : Fin k) :
    (weightMap l j).eval (.cons w .nil) =
      .cons (fun u => freeWeight l w j (u 0)) .nil := by
  rw [one ((weightMap l j).eval (.cons w .nil))]
  refine congrArg (fun a : Tensor (Vec k) => Tuple.cons a .nil) (funext fun u => ?_)
  change read (weightMap l j) w u = freeWeight l w j (u 0)
  simp only [weightMap, read_pipe, rowMap_read, freeWeight]

theorem dualMap_eval (l : Layout P k) (w : Tensor P) (j : Fin k) :
    (dualMap l j).eval (.cons w .nil) =
      .cons (fun u => dualBound l w j (u 0)) .nil := by
  rw [one ((dualMap l j).eval (.cons w .nil))]
  refine congrArg (fun a : Tensor (Vec k) => Tuple.cons a .nil) (funext fun u => ?_)
  change read (dualMap l j) w u = dualBound l w j (u 0)
  simp only [dualMap, read_pipe, rowMap_read, dualBound]

private theorem half_eval (x : ℝ) :
    half.eval (.cons (fun _ => x) .nil) = .cons (fun _ => x/2) .nil := by
  rw [one (half.eval (.cons (fun _ => x) .nil))]
  refine congrArg (fun a : Tensor R0 => Tuple.cons a .nil) (funext fun o => ?_)
  change (∑ _ : Coord [], x / ((2 : ℤ) : ℝ)) = x/2
  simp only [sum_scalar, Int.cast_ofNat]

def energyBound (l : Layout P k) (w : Tensor P) (j : Fin k) (c : Cap) : ℝ :=
  match c with
  | .remainder | .timeDual => cap l w j c / 2
  | _ => cap l w j c

theorem energyCap_eval (l : Layout P k) (w : Tensor P) (j : Fin k) (c : Cap) :
    (energyCap l j c).eval (.cons w .nil) =
      .cons (fun _ => energyBound l w j c) .nil := by
  cases c <;> simp only [energyCap, energyBound, TensorMap.pipeMaps_eval, capMap_eval, half_eval]

theorem freeDualCap_eval (l : Layout P k) (w : Tensor P) (j i : Fin k) :
    (freeDualCap l j i).eval (.cons w .nil) =
      .cons (fun _ => dualBound l w j i / 2) .nil := by
  simp only [freeDualCap, TensorMap.pipeMaps_eval, dualMap_eval]
  have atI : (scalarAt i).eval (.cons (fun u => dualBound l w j (u 0)) .nil) =
      .cons (fun _ => dualBound l w j i) .nil := by
    rw [one ((scalarAt i).eval (.cons (fun u => dualBound l w j (u 0)) .nil))]
    refine congrArg (fun a : Tensor R0 => Tuple.cons a .nil) (funext fun o => ?_)
    exact scalarAt_read (fun u => dualBound l w j (u 0)) i o
  rw [atI, half_eval]

private theorem freeBudgetArgs_eval (l : Layout P k) (w : Tensor P) (j : Fin k) (ε : ℝ) :
    (freeBudgetArgs l j).eval (.cons w (.cons (fun _ => ε) .nil)) =
      AdjointDefectEnclosure.freeArgs (freeWeight l w j) (dualBound l w j) (cap l w j .freeDual) ε := by
  unfold freeBudgetArgs
  simp only [TensorMap.pairMaps_eval, TensorMap.pipeMaps_eval]
  change (((weightMap l j).eval (.cons w .nil)).append ((dualMap l j).eval (.cons w .nil))).append
    (((capMap l j .freeDual).eval (.cons w .nil)).append (Tuple.cons (a := R0) (fun _ => ε) .nil)) = _
  rw [weightMap_eval, dualMap_eval, capMap_eval]
  rfl

theorem freeBudget_of_checks (l : Layout P k) (w : Tensor P) (j : Fin k)
    (pass : ∀ ε > 0, (freeBudgetCheck l j).Mem w (.cons (fun _ => ε) .nil)) :
    (∀ i, 0 < freeWeight l w j i) ∧ 0 ≤ cap l w j .freeDual ∧
      (∑ i, freeWeight l w j i * dualBound l w j i ^ 2) ≤ cap l w j .freeDual ^ 2 := by
  apply AdjointDefectEnclosure.free_budget
  intro ε hε
  simpa only [freeBudgetCheck, Region.Mem, TensorMap.pipeMaps_eval, freeBudgetArgs_eval] using pass ε hε

end
end AlpogeBuckmaster.Translation.AdjointDefectScalars
