import Translation.AssemblyRowFunctionalNativeOwn
import Translation.CellReductionNativePivotBasis

namespace AlpogeBuckmaster.Translation.AssemblyRows
open NumericalCertificates RealNode ComplexNode
open Breakdown.CertCell Breakdown.CellCert.CellAnalysis Breakdown.CellCert.CellFormula
open Breakdown.CertCell.CellCalculus
open CellReductionPivot (Poly)
open CellCalculusRecord (Layout NativePivotBases)
open private faceTestPoly from Translation.AssemblyRowOwnFaces
noncomputable section
set_option maxHeartbeats 1000000

variable {P : TensorTy} {s : RowShift.Layout n} {k : ℕ}
variable (l : Layout P s k) (b : NativePivotBases P s)
variable (K : Fin n) (ι : (s.mesh.cells K).resolved)

private abbrev sideCount (s : RowShift.Layout n) (K : Fin n) := CellCalculusLayout.sideCount (s.mesh.cells K).axis

private def faceGeometry (l : Layout P s k) (K : Fin n) (f : Fin (sideCount s K)) :
    RowFaceGeometry P :=
  RowFaceGeometry.fromWalls (l.endpoints K) (CellCalculusLayout.sideTag (s.mesh.cells K).axis f)

/-- The own row reuses the selected relation-block face basis and layout walls. -/
def packedOwnFaceViews : OwnFaceViews P (sideCount s K) (sideCount s K) ((s.mesh.cells K).degree ι).1.toNat where
  gradientGeometry := faceGeometry l K
  gradientBasis f df := Poly.basis (b.face K ι f) df.val
  pressureGeometry := faceGeometry l K
  pressureBasis f df := Poly.basis (b.face K ι f) df.val

private theorem packedFaceBasis
    (w : Tensor P) (f : Fin (sideCount s K)) (d : Fin (((s.mesh.cells K).degree ι).1.toNat + 2))
    (axis : ((l.mesh w).box K).r₁ = 0 ↔ (s.mesh.cells K).axis = true)
    (box : IsCellBox ((l.mesh w).box K))
    (pass : IncludedAt w (l.pivotBasisCertificate b).premise (l.pivotBasisCertificate b).conclusion) :
    (Poly.basis (b.face K ι f) d.val).decode w =
      faceTestPoly (CellCalculusLayout.layout s (l.rowData w) K ι |>.segment f) d.val := by
  let L := CellCalculusLayout.layout s (l.rowData w) K ι
  let tag := CellCalculusLayout.sideTag (s.mesh.cells K).axis f
  have checked := (l.nativeBasis_checked_of_pass b w pass K ι axis).2.2 f
  exact nativeFaceBasis_eq _ w L.box tag box d checked

/-- The passing relation-block basis pins both side families of the own row. -/
theorem packedOwnFaceViews_matches (w : Tensor P)
    (axis : ((l.mesh w).box K).r₁ = 0 ↔ (s.mesh.cells K).axis = true)
    (box : IsCellBox ((l.mesh w).box K))
    (pass : IncludedAt w (l.pivotBasisCertificate b).premise (l.pivotBasisCertificate b).conclusion) :
    OwnFaceViews.Matches (CellCalculusLayout.layout s (l.rowData w) K ι)
      (packedOwnFaceViews l b K ι) w := by
  let L := CellCalculusLayout.layout s (l.rowData w) K ι
  have geometry (f : Fin L.segCount) : (faceGeometry l K f).Matches w L.box (L.segment f) :=
    RowFaceGeometry.fromWalls_matches (l.endpoints K) _ w L.box CellCalculusLayout.intervalCoef
      (l.endpoints_eq w K)
  constructor
  · exact geometry
  · intro f j
    exact packedFaceBasis l b K ι w f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ axis box pass
  · exact geometry
  · intro f j
    exact packedFaceBasis l b K ι w f ⟨j.val, Nat.lt_succ_of_lt (Nat.lt_succ_of_lt j.isLt)⟩ axis box pass

end
end AlpogeBuckmaster.Translation.AssemblyRows
