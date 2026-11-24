import Translation.AssemblyRowFunctionalNativeActuators
import Translation.AssemblyCellBlockStatic
import Auxiliary.EnergyLeafLowSlots
import Auxiliary.ComplexCoordinates
import Batteries.Tactic.OpenPrivate

namespace AlpogeBuckmaster.Translation.AssemblyCellBlocks.Packed
open NumericalCertificates RealNode ComplexNode Breakdown.CertCell CellCalculusRecord
open Breakdown.CertCell.Assembly
open AssemblyRows
open ComplexNode.CoordinateEvaluation (gate_cast)
private abbrev gatherGate := @ComplexNode.CoordinateEvaluation.gate
open private sum_cons from Auxiliary.EnergyLeafLowSlots
noncomputable section

abbrev RowEnvelopeData (m k d : ℕ) : TensorTy := ⟨.complex,[m,k,d+1,d+1]⟩

/-- Packed envelope addresses share the fixed cell plan's mode dictionary. -/
abbrev PackedRowEnvelopeViews (p : CellPlan n) (P : TensorTy) (k degree : ℕ) :=
  ∀ K, TensorMap [P] [RowEnvelopeData (Fintype.card (p.modes K)) k degree]

def rowEnvelopeCoordinate (ι : Fin modes) (i : Fin k) (r z : Fin (degree+1)) :
    Coord [modes,k,degree+1,degree+1] :=
  Fin.cases ι (Fin.cases i (Fin.cases r (Fin.cases z (fun j => j.elim0))))

/-- Gather one indexed harmonic and actuator into the coefficient table for its envelope. -/
def gatherRowEnvelope (ι : Fin modes) (i : Fin k) (degree : ℕ) :
    TensorMap [RowEnvelopeData modes k degree] [CMat (degree+1) (degree+1)] :=
  tensorMap [w] =>
    letTensor coef : CMat (degree+1) (degree+1) :=
      ∑ᵀ (u,v) over [w[mode,actuator,r,z]] =>
        δ[mode,.integer ι.val] * δ[actuator,.integer i.val] * δ[u,r] * δ[v,z] * w;
    yieldTensors [coef]

private def zeroRowEnvelope (P : TensorTy) (degree : ℕ) : TensorMap [P] [CMat (degree+1) (degree+1)] :=
  tensorMap [_w] =>
    letTensor coef : CMat (degree+1) (degree+1) := ∑ᵀ (u,v) over [] => 0;
    yieldTensors [coef]

theorem gatherRowEnvelope_at (ι : Fin modes) (i : Fin k) (degree : ℕ)
    (w : Tensor (RowEnvelopeData modes k degree)) (r z : Fin (degree+1)) :
    ((gatherRowEnvelope ι i degree).eval (.cons w .nil)).get .here (pairCoord r z) =
      w (rowEnvelopeCoordinate ι i r z) := by
  change (∑ q : Coord [modes,k,degree+1,degree+1],
    (gatherGate (q 0) ι : ℂ) * (gatherGate (q 1) i : ℂ) * (gatherGate r (q 2) : ℂ) * (gatherGate z (q 3) : ℂ) * w q) = _
  rw [sum_cons]
  simp_rw [sum_cons (a := k),sumMatrix]
  change (∑ a : Fin modes, ∑ b : Fin k, ∑ c : Fin (degree+1), ∑ d : Fin (degree+1),
    (gatherGate a ι : ℂ) * (gatherGate b i : ℂ) * (gatherGate r c : ℂ) * (gatherGate z d : ℂ) *
      w (rowEnvelopeCoordinate a b c d)) = _
  simp [gate_cast, mul_ite, ite_mul]

variable {shift : RowShift.Layout n} {p : CellPlan n}

/-- The fixed certificate and the replay both gather the same packed harmonic slot. -/
def PackedRowEnvelopeViews.lookup (views : PackedRowEnvelopeViews p P k degree)
    (K : Fin n) (ι : ℤ × ℤ) (i : Fin k) : TensorMap [P] [CMat (degree+1) (degree+1)] :=
  if h : ι ∈ p.modes K then
    (views K).pipeMaps (gatherRowEnvelope (p.modeIndex K ⟨ι,h⟩) i degree)
  else zeroRowEnvelope P degree

def PackedRowEnvelopeViews.decode (views : PackedRowEnvelopeViews p P k degree)
    (l : FiniteLayout P shift k) (w : Tensor P) (D : CellLayerData k C e m)
    (same : l.toLayout.mesh w = D.mesh)
    (A : AssemblyEntry (l.withCharges w D same) (l.decodeWithPins w D same)) :
    RowEnvelopeViews A degree P := fun K ι i =>
  views.lookup (K.cast (congrArg CellMesh.count same).symm) ι.val i

theorem PackedRowEnvelopeViews.coef_of_mem (views : PackedRowEnvelopeViews p P k degree)
    (l : FiniteLayout P shift k) (w : Tensor P) (D : CellLayerData k C e m)
    (same : l.toLayout.mesh w = D.mesh)
    (A : AssemblyEntry (l.withCharges w D same) (l.decodeWithPins w D same))
    (K : Fin D.mesh.count) (ι : (A.blocks K).actuatorRows) (i : Fin k) (r z : Fin (degree+1))
    (h : ι.val ∈ p.modes (K.cast (congrArg CellMesh.count same).symm)) :
    (rowEnvelopePoly (views.decode l w D same A) w K ι i).coef r z =
      ((views (K.cast (congrArg CellMesh.count same).symm)).eval (.cons w .nil)).get .here
        (rowEnvelopeCoordinate (p.modeIndex (K.cast (congrArg CellMesh.count same).symm) ⟨ι.val,h⟩) i r z) := by
  change (((views.decode l w D same A) K ι i).eval (.cons w .nil)).get .here (pairCoord r z) = _
  let q : Fin n := K.cast (congrArg CellMesh.count same).symm
  have hq : ι.val ∈ p.modes q := h
  have view : (views.decode l w D same A) K ι i =
      (views q).pipeMaps (gatherRowEnvelope (p.modeIndex q ⟨ι.val,hq⟩) i degree) :=
    dite_eq_left hq
  change (((views.decode l w D same A) K ι i).eval (.cons w .nil)).get .here (pairCoord r z) =
    ((views q).eval (.cons w .nil)).get .here (rowEnvelopeCoordinate (p.modeIndex q ⟨ι.val,hq⟩) i r z)
  rw [view, TensorMap.pipeMaps_eval]
  generalize (views q).eval (.cons w .nil) = u
  cases u with | cons x tail => cases tail; exact gatherRowEnvelope_at _ _ _ _ _ _

theorem PackedRowEnvelopeViews.coef_of_not_mem (views : PackedRowEnvelopeViews p P k degree)
    (l : FiniteLayout P shift k) (w : Tensor P) (D : CellLayerData k C e m)
    (same : l.toLayout.mesh w = D.mesh)
    (A : AssemblyEntry (l.withCharges w D same) (l.decodeWithPins w D same))
    (K : Fin D.mesh.count) (ι : (A.blocks K).actuatorRows) (i : Fin k) (r z : Fin (degree+1))
    (h : ι.val ∉ p.modes (K.cast (congrArg CellMesh.count same).symm)) :
    (rowEnvelopePoly (views.decode l w D same A) w K ι i).coef r z = 0 := by
  change (((views.decode l w D same A) K ι i).eval (.cons w .nil)).get .here (pairCoord r z) = _
  let q : Fin n := K.cast (congrArg CellMesh.count same).symm
  have hq : ι.val ∉ p.modes q := h
  have view : (views.decode l w D same A) K ι i = zeroRowEnvelope P degree :=
    dite_eq_right hq
  rw [view]
  rfl

end
end AlpogeBuckmaster.Translation.AssemblyCellBlocks.Packed
