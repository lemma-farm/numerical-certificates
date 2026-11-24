import Translation.TreeGaugePhysical
import Translation.TreeGaugeFaceRow
import Translation.TreeGaugeStack
import Translation.TreeCandidateIntVector

namespace AlpogeBuckmaster.Translation.TreeGaugePhysical
open NumericalCertificates RealNode Breakdown.CellCert.CellAnalysis
open Breakdown.CellCert.CellCoordinates TreeCandidate TreeCandidate.Program
open ComplexNode (CVec)
open TreeGauge (PressureFace)
open CellReductionCredit (wallTuple)
noncomputable section

private def zeroVector (n : ℕ) : Values P (Vec n) :=
  tensorMap [_w] =>
    letTensor out : Vec n := ∑ᵀ (_j) over [] => 0;
    yieldTensors [out]

private def zeroScalar : Values P R0 :=
  tensorMap [_w] =>
    letTensor out : R0 := ∑ᵀ over [] => 0;
    yieldTensors [out]

/-- Absent pressure faces contribute zero. Every present face reads the
selected basis row and bounds from its original cell. -/
def faceInputs (tree : Values P (CVec total)) (face : Fin rows → Option (FaceRow P terms)) :
    PressureInputs P rows terms where
  coefficients := stackRows (fun r => ((face r).map FaceRow.coefficients).getD (zeroVector terms))
  low := stackScalars (fun r => ((face r).map FaceRow.low).getD zeroScalar)
  high := stackScalars (fun r => ((face r).map FaceRow.high).getD zeroScalar)
  radial := tree.pipeMaps (Packed.intVector (fun r => if ((face r).map FaceRow.radial).getD false then 1 else 0))

def decodedFace (face : Option (FaceRow P terms)) (B : CellBox) : PressureFace :=
  match face with
  | none => PressureFace.ofKey .private_
  | some src => src.pressure B

theorem faceInputs_matches (tree : Values P (CVec total)) (face : Fin rows → Option (FaceRow P terms))
    (box : Fin rows → CellBox) (w : Tensor P) (terms_pos : 1 ≤ terms)
    (valid : ∀ r, IsCellBox (box r))
    (walls : ∀ r a, face r = some a → a.walls.eval (.cons w .nil) = wallTuple (box r))
    (basis : ∀ r a, face r = some a →
      CellBasis.Checked (Program.read a.basis w) 0 (a.face (box r)).lo (a.face (box r)).hi) :
    (faceInputs tree face).Matches w (fun r => decodedFace (face r) (box r)) := by
  constructor
  · intro r
    cases h : face r with
    | none => simpa [h, decodedFace, PressureFace.ofKey] using terms_pos
    | some a =>
      simpa only [h, decodedFace, FaceRow.pressure] using a.fits
  · intro r j
    change Program.read (stackRows (fun i => ((face i).map FaceRow.coefficients).getD (zeroVector terms)))
      w (pairCoord r j) = _
    rw [stackRows_read]
    cases h : face r with
    | none =>
      change (0 : ℝ) = if j.val < 1 then 0 else 0
      simp
    | some a => exact a.coefficient_at w (box r) (valid r) (basis r a h) j
  · intro r
    change Program.read (stackScalars (fun i => ((face i).map FaceRow.low).getD zeroScalar))
      w (vecCoord r) = _
    rw [stackScalars_read]
    cases h : face r with
    | none => rfl
    | some a =>
      simpa only [h, Option.map_some, Option.getD_some, decodedFace, FaceRow.pressure] using
        a.low_at w (box r) (walls r a h) _
  · intro r
    change Program.read (stackScalars (fun i => ((face i).map FaceRow.high).getD zeroScalar))
      w (vecCoord r) = _
    rw [stackScalars_read]
    cases h : face r with
    | none => rfl
    | some a =>
      simpa only [h, Option.map_some, Option.getD_some, decodedFace, FaceRow.pressure] using
        a.high_at w (box r) (walls r a h) _
  · intro r
    change Program.read (tree.pipeMaps (Packed.intVector
      (fun i => if ((face i).map FaceRow.radial).getD false then 1 else 0))) w (vecCoord r) = _
    rw [read_pipeMaps]
    have flag := congrFun (Packed.intVector_read
      (fun i : Fin rows => if ((face i).map FaceRow.radial).getD false then 1 else 0) (Program.read tree w))
      (vecCoord r)
    change Program.read (Packed.intVector
      (fun i => if ((face i).map FaceRow.radial).getD false then 1 else 0)) (Program.read tree w) (vecCoord r) =
      (if ((face r).map FaceRow.radial).getD false then 1 else 0 : ℤ) at flag
    rw [flag]
    cases h : face r <;> simp [decodedFace, PressureFace.ofKey, FaceRow.radial, FaceRow.pressure,
      FaceRow.face, CellCalculusLayout.face]

theorem faceInputs_matchesKeys (tree : Values P (CVec total)) (face : Fin rows → Option (FaceRow P terms))
    (box : Fin rows → CellBox) (w : Tensor P) (terms_pos : 1 ≤ terms)
    (valid : ∀ r, IsCellBox (box r))
    (walls : ∀ r a, face r = some a → a.walls.eval (.cons w .nil) = wallTuple (box r))
    (basis : ∀ r a, face r = some a →
      CellBasis.Checked (Program.read a.basis w) 0 (a.face (box r)).lo (a.face (box r)).hi)
    (key : Fin rows → SkeletonKey)
    (actual : ∀ r, decodedFace (face r) (box r) = PressureFace.ofKey (key r)) :
    (faceInputs tree face).Matches w (PressureFace.ofKey ∘ key) :=
  Eq.mp (congrArg (fun f => (faceInputs tree face).Matches w f) (funext actual))
    (faceInputs_matches tree face box w terms_pos valid walls basis)

end
end AlpogeBuckmaster.Translation.TreeGaugePhysical
