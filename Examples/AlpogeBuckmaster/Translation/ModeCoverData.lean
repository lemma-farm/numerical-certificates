import Auxiliary.ComplexCoordinates
import Certificate.ModeCoverData
import Translation.ModeCover
import Auxiliary.FarFieldChecks
import Translation.JetSelectedIndex

namespace AlpogeBuckmaster.Translation.ModeCoverData

open NumericalCertificates RealNode Breakdown.CertCell Breakdown.CertCell.TailBand
open ModeCover (Plane scalarArgs args_positive)
open ComplexNode.CoordinateEvaluation (sum_scalar)
open private keep coordinates weakSide cutoffEvaluator from Certificate.ModeCoverData
open private point clearance cellClearance_eval clearance_nonneg max_formula from Translation.CellCover
open private withInputs inputRefs liftRefs withBound withVars scalarSlot from NumericalCertificates.DSL
open private lookup sumPositions from NumericalCertificates.Real
noncomputable section

def wallsAt (walls : TensorMap [P] [CellMesh.Data n]) (w : Tensor P) : Tensor (CellMesh.Data n) :=
  (walls.eval (.cons w .nil)).get .here

def cutoffGap (shape : ModeCover.Shape) (R : ℝ) (p : Plane) : ℝ :=
  match shape with
  | .ray => planeRadius p - R
  | .square => max p.1 p.2 - R

private theorem cutoff_eval (shape : ModeCover.Shape) (R : ℝ) (p : Plane) :
    (cutoffEvaluator shape).eval (scalarArgs [R,p.1,p.2]) = scalarArgs [cutoffGap shape R p] := by
  cases shape
  · have h : (∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [], (planeRadius p-R)) = planeRadius p-R := by
      rw [sum_scalar,sum_scalar,sum_scalar]
    exact congrArg (fun x : ℝ => (Tuple.cons (fun _ => x) .nil : Tuple Tensor [R0])) h
  · let expression := (p.1+p.2+Real.sqrt ((p.1-p.2)^2))/2-R
    have h : (∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [], expression) = max p.1 p.2-R := by
      rw [sum_scalar,sum_scalar,sum_scalar]
      change (p.1+p.2+Real.sqrt ((p.1-p.2)^2))/2-R = max p.1 p.2-R
      rw [max_formula]
    exact congrArg (fun x : ℝ => (Tuple.cons (fun _ => x) .nil : Tuple Tensor [R0])) h

private theorem radius_eq (radius : TensorMap [P] [R0]) (w : Tensor P) :
    radius.eval (.cons w .nil) = scalarArgs [ModeCover.Shape.readRadius radius w] := by
  rw [FarField.singleton_eq (radius.eval _)]
  apply congrArg (fun f : Tensor R0 => (.cons f .nil : Tuple Tensor [R0]))
  funext t
  apply congrArg
  funext i
  exact Fin.elim0 i

private theorem cutoffMargin_eval (shape : ModeCover.Shape) (radius : TensorMap [P] [R0])
    (w : Tensor P) (ε : ℝ) (p : Plane) :
    (cutoffMargin shape radius).eval (.cons w (FarField.planeTests ε p)) =
      scalarArgs [cutoffGap shape (ModeCover.Shape.readRadius radius w) p] := by
  rw [cutoffMargin, TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval, TensorMap.pipeMaps_eval]
  change (cutoffEvaluator shape).eval ((radius.eval (.cons w .nil)).append
    (scalarArgs [p.1,p.2])) = _
  rw [radius_eq]
  exact cutoff_eval shape _ p

private theorem weakSide_eval (negative : Bool) (x : ℝ) :
    (weakSide negative).eval (scalarArgs [x]) =
      scalarArgs [if 0 ≤ (if negative then -x else x) then 1 else 0] := by
  cases negative <;>
    simp only [weakSide, withInputs, inputRefs, liftRefs, withBound, withVars, scalarSlot,
      TensorMap.eval, Step.eval, lookup, selectTensors, sumPositions, JetSpline.nonnegativeSide_eval,
      Expr.eval, Bool.false_eq_true, ↓reduceIte, scalarArgs, Tuple.get, sum_scalar]

private theorem positivePlane_mem (w : Tensor P) (ε : ℝ) (p : Plane) :
    (positivePlane P).Mem w (FarField.planeTests ε p) ↔ 0 < ε ∧ p ∈ halfPlane :=
  (args_positive [ε,p.1,p.2]).trans
    (by simp [halfPlane, Set.mem_prod, Set.mem_Ioi])

theorem exteriorRegion_mem (walls : TensorMap [P] [CellMesh.Data n])
    (layout : CellMesh.Layout n) (w : Tensor P) (ε : ℝ) (p : Plane) :
    (exteriorRegion walls).Mem w (FarField.planeTests ε p) ↔
      0 < ε ∧ p ∈ (CellMesh.decodeMesh layout (wallsAt walls w)).exterior ∩ halfPlane := by
  unfold exteriorRegion Region.Mem
  rw [TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval, TensorMap.pipeMaps_eval]
  change allPositive (FarField.exteriorDomain n).shapes ((FarField.exteriorDomain n).residuals.eval
    ((walls.eval (.cons w .nil)).append (FarField.planeTests ε p))) ↔ _
  rw [FarField.singleton_eq (walls.eval _)]
  exact FarField.exteriorDomain_mem layout (wallsAt walls w) ε p

private theorem positivity_iff (gap : ℝ) : allPositive [[]] (scalarArgs [gap]) ↔ 0 < gap :=
  (args_positive [gap]).trans (by simp)

private theorem cutoff_region (shape : ModeCover.Shape) (R : ℝ) (p : Plane) :
    p ∈ shape.region R ↔ p ∈ halfPlane ∧ 0 < cutoffGap shape R p := by
  cases shape <;>
    simp [ModeCover.Shape.region, planeRayRegion, planeSquareExterior, cutoffGap, sub_pos, lt_max_iff, and_or_left]

theorem rayDomain_mem (shape : ModeCover.Shape) (radius : TensorMap [P] [R0])
    (w : Tensor P) (ε : ℝ) (p : Plane) :
    (rayDomain shape radius).Mem w (FarField.planeTests ε p) ↔
      0 < ε ∧ p ∈ shape.region (ModeCover.Shape.readRadius radius w) := by
  rw [rayDomain, Region.inter_mem, positivePlane_mem, cutoff_region]
  change (0 < ε ∧ p ∈ halfPlane) ∧
    allPositive [[]] ((cutoffMargin shape radius).eval (.cons w (FarField.planeTests ε p))) ↔ _
  rw [cutoffMargin_eval, positivity_iff, and_assoc]

theorem compactDomain_mem (shape : ModeCover.Shape) (walls : TensorMap [P] [CellMesh.Data n])
    (layout : CellMesh.Layout n) (radius : TensorMap [P] [R0]) (w : Tensor P) (ε : ℝ) (p : Plane) :
    (compactDomain shape walls radius).Mem w (FarField.planeTests ε p) ↔
      0 < ε ∧ p ∈ shape.compactRegion (ModeCover.Shape.readRadius radius w)
        (CellMesh.decodeMesh layout (wallsAt walls w)) := by
  rw [compactDomain, Region.inter_mem, exteriorRegion_mem walls layout]
  change (0 < ε ∧ p ∈ (CellMesh.decodeMesh layout (wallsAt walls w)).exterior ∩ halfPlane) ∧
    allPositive [[]] (((cutoffMargin shape radius).pipeMaps (weakSide true)).eval
      (.cons w (FarField.planeTests ε p))) ↔ _
  rw [TensorMap.pipeMaps_eval, cutoffMargin_eval, weakSide_eval, positivity_iff]
  constructor
  · rintro ⟨⟨he,hp⟩,h⟩
    have le : cutoffGap shape (ModeCover.Shape.readRadius radius w) p ≤ 0 := by
      by_contra hn
      simp [hn] at h
    exact ⟨he,hp,fun h => (not_lt_of_ge le) ((cutoff_region _ _ _).1 h).2⟩
  · rintro ⟨he,hp,hn⟩
    have le : cutoffGap shape (ModeCover.Shape.readRadius radius w) p ≤ 0 :=
      le_of_not_gt fun h => hn ((cutoff_region _ _ _).2 ⟨hp.2,h⟩)
    exact ⟨⟨he,hp⟩,by simp [le]⟩

theorem cellDomain_mem (walls : TensorMap [P] [CellMesh.Data n]) (K : Fin n)
    (w : Tensor P) (ε : ℝ) (p : Plane) :
    (cellDomain walls K).Mem w (FarField.planeTests ε p) ↔
      0 < ε ∧ p ∈ (CellMesh.decodeBox (wallsAt walls w) K).rect ∩ halfPlane := by
  rw [cellDomain, Region.inter_mem, positivePlane_mem]
  unfold Region.Mem
  rw [TensorMap.pipeMaps_eval, TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval, TensorMap.pipeMaps_eval]
  have coords : ((coordinates P).eval (.cons w (FarField.planeTests ε p))) = scalarArgs [p.1,p.2] := rfl
  rw [coords, show (keep P).eval (.cons w (FarField.planeTests ε p)) = .cons w .nil from rfl]
  rw [FarField.singleton_eq (walls.eval (.cons w .nil))]
  change (0 < ε ∧ p ∈ halfPlane) ∧ allPositive [[]]
    ((weakSide false).eval ((CellCover.cellClearance K).eval (point (wallsAt walls w) p.1 p.2))) ↔ _
  have clearance_eq : (CellCover.cellClearance K).eval (point (wallsAt walls w) p.1 p.2) =
      scalarArgs [clearance (wallsAt walls w) p.1 p.2 K] := by
    rw [FarField.singleton_eq ((CellCover.cellClearance K).eval _)]
    exact congrArg (fun f : Tensor R0 => (.cons f .nil : Tuple Tensor [R0]))
      (funext (cellClearance_eval _ _ _ _))
  rw [clearance_eq, weakSide_eval, positivity_iff]
  by_cases hc : 0 ≤ clearance (wallsAt walls w) p.1 p.2 K
  · simp [hc, (clearance_nonneg _ _ _ _).1 hc]
  · simp [hc, show p ∉ (CellMesh.decodeBox (wallsAt walls w) K).rect from
      fun h => hc ((clearance_nonneg _ _ _ _).2 h)]

theorem withSeed_mem (g : Region P FarField.PlaneTests) (w : Tensor P)
    (q : Tensor (Vec k)) (ε : ℝ) (p : Plane) :
    (withSeed k g).Mem w (.cons q (FarField.planeTests ε p)) ↔ g.Mem w (FarField.planeTests ε p) := by
  unfold withSeed Region.Mem
  rw [TensorMap.pipeMaps_eval]
  rfl

end
end AlpogeBuckmaster.Translation.ModeCoverData
