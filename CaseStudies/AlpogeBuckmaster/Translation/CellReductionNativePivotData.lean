import Translation.CellReductionPivotMoments
import Translation.CellCalculusRecord

namespace AlpogeBuckmaster.Translation.CellCalculusRecord
open NumericalCertificates RealNode ComplexNode
open Breakdown.CellCert.CellAnalysis Breakdown.CellCert.CellFormula
open CellReductionCredit (ScalarMap scalarAt scalarCoord)
open CellReductionPivot
open private wallEndpoint wallEndpoint_eval from Translation.CellCalculusRecord
noncomputable section

variable {P : TensorTy} {s : RowShift.Layout n} {k : ℕ}

private abbrev volSize (s : RowShift.Layout n) (K : Fin n) (ι : ℤ × ℤ) :=
  ((s.mesh.cells K).degree ι).2 + 1

private abbrev sideSize (s : RowShift.Layout n) (K : Fin n) (ι : ℤ × ℤ) :=
  ((s.mesh.cells K).degree ι).1.toNat + 2

private abbrev faceCount (s : RowShift.Layout n) (K : Fin n) :=
  CellCalculusLayout.sideCount (s.mesh.cells K).axis

/-- Coefficient views sized for the selected native mode. Face tables are
unweighted, including horizontal faces on the radial axis. -/
structure NativePivotBases (P : TensorTy) (s : RowShift.Layout n) where
  radial : ∀ K (ι : (s.mesh.cells K).resolved), TensorMap [P] [Mat (volSize s K ι) (volSize s K ι)]
  height : ∀ K (ι : (s.mesh.cells K).resolved), TensorMap [P] [Mat (volSize s K ι) (volSize s K ι)]
  face : ∀ K (ι : (s.mesh.cells K).resolved), Fin (faceCount s K) →
    TensorMap [P] [Mat (sideSize s K ι) (sideSize s K ι)]

private def Layout.wallScalar (l : Layout P s k) (K : Fin n) (i : Fin 4) : ScalarMap P :=
  l.walls.pipeMaps (wallEndpoint K i)

private theorem Layout.wallScalar_eval (l : Layout P s k) (w : Tensor P) (K : Fin n) (i : Fin 4) :
    scalarAt (l.wallScalar K i) w =
      CellMesh.readWall (project l.walls w) (CellMesh.wall K i) := by
  unfold Layout.wallScalar scalarAt
  rw [TensorMap.pipeMaps_eval, projection_tuple, wallEndpoint_eval]
  rfl

private def Layout.faceLevelScalar (l : Layout P s k) (K : Fin n) :
    Fin (CellCalculusLayout.sideCount (s.mesh.cells K).axis) → ScalarMap P :=
  fun f => l.wallScalar K (CellCalculusLayout.sideTag (s.mesh.cells K).axis f)

private def nativeFaceIsRadial (s : RowShift.Layout n) (K : Fin n) :
    Fin (CellCalculusLayout.sideCount (s.mesh.cells K).axis) → Bool :=
  fun f => decide ((CellCalculusLayout.sideTag (s.mesh.cells K).axis f).val < 2)

set_option maxHeartbeats 600000 in
def Layout.pivotPolynomials (l : Layout P s k) (b : NativePivotBases P s)
    (u : Tensor (RowShift.Data s)) (K : Fin n) (ι : (s.mesh.cells K).resolved) :
    PolynomialMaps P (CellCalculusLayout.layout s u K ι) := by
  refine ⟨(s.mesh.cells K).axis, ?_, ?_, l.wallScalar K 0, l.wallScalar K 1,
    l.wallScalar K 2, l.wallScalar K 3, ?_, ?_, ?_, ?_⟩
  · exact nativeFaceIsRadial s K
  · change (↥({ι.1.1} : Finset ℤ) → ℤ)
    exact fun mode => mode.val * Int.ofNat s.rows.azimuthOrder
  · change TensorMap [P] [Mat (volSize s K ι) (volSize s K ι)]
    exact b.radial K ι
  · change TensorMap [P] [Mat (volSize s K ι) (volSize s K ι)]
    exact b.height K ι
  · change Fin (faceCount s K) → TensorMap [P] [Mat (sideSize s K ι) (sideSize s K ι)]
    exact b.face K ι
  · change Fin (faceCount s K) → ScalarMap P
    exact l.faceLevelScalar K

set_option maxHeartbeats 650000 in
theorem Layout.pivotGeometry (l : Layout P s k) (b : NativePivotBases P s)
    (w : Tensor P) (K : Fin n) (ι : (s.mesh.cells K).resolved)
    (axis : ((l.mesh w).box K).r₁ = 0 ↔ (s.mesh.cells K).axis = true) :
    (l.pivotPolynomials b (l.rowData w) K ι).Geometry w := by
  constructor
  · exact axis.symm
  · intro f
    rfl
  · intro mode
    change (((mode.val * Int.ofNat s.rows.azimuthOrder : ℤ) : ℝ)) =
      ((mode.val : ℤ) : ℝ) * (s.rows.azimuthOrder : ℝ)
    push_cast
    norm_num [ProfileKey.azimuthOrder]
  · rw [Layout.pivotPolynomials, Layout.wallScalar_eval, l.walls_eq]
    rfl
  · rw [Layout.pivotPolynomials, Layout.wallScalar_eval, l.walls_eq]
    rfl
  · rw [Layout.pivotPolynomials, Layout.wallScalar_eval, l.walls_eq]
    rfl
  · rw [Layout.pivotPolynomials, Layout.wallScalar_eval, l.walls_eq]
    rfl
  · intro f
    let tag := CellCalculusLayout.sideTag (s.mesh.cells K).axis f
    change scalarAt (l.wallScalar K tag) w =
      (CellCalculusLayout.face ((l.mesh w).box K) CellCalculusLayout.intervalCoef tag).level
    rw [Layout.wallScalar_eval, l.walls_eq]
    have matchWall (e : Fin 4) :
        CellMesh.readWall (RowFamily.meshData s.rows (RowShift.rowData s (l.rowData w)))
          (CellMesh.wall K e) =
          (CellCalculusLayout.face ((l.mesh w).box K) CellCalculusLayout.intervalCoef e).level := by
      fin_cases e <;> rfl
    exact matchWall tag
  · intro f
    rfl
  · intro f
    rfl

end
end AlpogeBuckmaster.Translation.CellCalculusRecord
