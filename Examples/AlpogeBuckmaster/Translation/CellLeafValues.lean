import Translation.CellLeafMargins
import Translation.CellLeafRegular
import Translation.CellLeafBounds

namespace AlpogeBuckmaster.Translation.CellLeaf
open NumericalCertificates RealNode ComplexNode Breakdown Breakdown.CertCell Breakdown.CertCell.CellCalculus
open Breakdown.CellCert.CellAnalysis
noncomputable section

def FloorPass (f : Tensor (Vec 5)) : Prop :=
  ∀ ε : ℝ, 0 < ε → allPositive [[],[]] (floorSigns.eval (floorArgs f ε))

def MarginPass (T : LeafValues) (i : CellMesh.Key) (a : ModeCoefficients) (ch : ModeCharges)
    (p : ℝ × ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → allPositive [[],[],[],[],[]] (margins.eval (marginArgs T i a ch p ε))

def MatrixPass (T : LeafValues) (i : CellMesh.Key) (p : ℝ × ℝ) (a : ModeCoefficients)
    (S : Fin 3 → Fin 3 → ℂ) (V : Fin 3 → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → 0 < (CellLeafBounds.matrix.eval (CellLeafBounds.matrixInputs T i p a S V ε)).get
    .here CellLeafBounds.zeroCoord

def PointPass (box : CellBox) (T : LeafValues) (ch : ModeCharges) (i : CellMesh.Key) (p : ℝ × ℝ)
    (S : Fin 3 → Fin 3 → ℂ) (V : Fin 3 → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → 0 < (CellLeafBounds.pointwise.eval
    (CellLeafBounds.pointwiseInputs box T ch i p S V ε)).get .here CellLeafBounds.zeroCoord

attribute [local irreducible] FloorPass MarginPass MatrixPass PointPass HermitianChecks

structure ResidualChecks (floorTests marginTests hermitianTests matrixTests pointTests : Prop) : Prop where
  floors : floorTests
  bounds : marginTests
  coefficients : hermitianTests
  matrix : matrixTests
  pointwise : pointTests

/-- The matrix upper bound includes the axis. Only the second matrix
inequality uses the punctured rectangle from the paper. -/
abbrev Checks (s : Layout P n) (w : Tensor P) (K : Fin n) (box : CellBox)
    (coef : CellMesh.Key → ℝ × ℝ → ModeCoefficients) (ch : ModeCharges) : Prop :=
  ResidualChecks
    (∀ i ∈ (s.mesh.cells K).resolved, FloorPass (floorVector s w K i))
    (∀ i ∈ (s.mesh.cells K).resolved, ∀ p ∈ box.rect, MarginPass (decode s w K) i (coef i p) ch p)
    (∀ i : (s.mesh.cells K).resolved, HermitianChecks (projected (s.field K i).coefficients w))
    (∀ i ∈ (s.mesh.cells K).resolved, ∀ p ∈ box.rect, ∀ S V, MatrixPass (decode s w K) i p (coef i p) S V)
    (∀ i ∈ (s.mesh.cells K).resolved, ∀ p ∈ box.rect, p.1 ≠ 0 →
      ∀ S V, PointPass box (decode s w K) ch i p S V)

attribute [local semireducible] FloorPass MarginPass MatrixPass PointPass
attribute [local irreducible] floorSigns margins CellLeafBounds.matrix CellLeafBounds.pointwise
  EnergyLeaf.decodeLocalCoefficients floorVector allPositive

theorem Checks.sound {s : Layout P n} {w : Tensor P} {K : Fin n} {box : CellBox}
    {coef : CellMesh.Key → ℝ × ℝ → ModeCoefficients} {ch : ModeCharges} (h : Checks s w K box coef ch) :
    IsLeafValues box (s.mesh.cells K).resolved coef ch (decode s w K) := by
  have sign (i : CellMesh.Key) (hi : i ∈ (s.mesh.cells K).resolved) :=
    (floorSigns_iff (floorVector s w K i)).mp (h.floors i hi)
  have bounds (i : CellMesh.Key) (hi : i ∈ (s.mesh.cells K).resolved) (p : ℝ × ℝ) (hp : p ∈ box.rect) :=
    (margins_iff (decode s w K) i (coef i p) ch p).mp (h.bounds i hi p hp)
  refine ⟨fun i hi => (sign i hi).1, fun i hi p hp => (bounds i hi p hp).1,
    fun i hi => (sign i hi).2, fun i hi p hp => (bounds i hi p hp).2.1, ?_,
    fun i _ => regular s w K i box, ?_, ?_, fun i hi p hp => (bounds i hi p hp).2.2,
    fun i _ => symmetric s w K i⟩
  · intro i hi p _
    change (localMatrix s w K i p).IsHermitian
    rw [localMatrix_of_mem s w K i hi]
    exact matrixAt_isHermitian _ (h.coefficients ⟨i,hi⟩) p
  · intro i hi p hp S V
    exact (CellLeafBounds.matrix_iff (decode s w K) i p (coef i p) S V).mp (h.matrix i hi p hp S V)
  · intro i hi p hp hr S V
    exact (CellLeafBounds.pointwise_iff box (decode s w K) ch i p S V).mp (h.pointwise i hi p hp hr S V)

theorem leaves_valid {s : Layout P n} {w : Tensor P} {D : CellLayerData k C nE nM}
    (count : D.mesh.count = n) (R : CellCalculusEntry D)
    (resolved : ∀ K, D.mesh.resolved K = (s.mesh.cells (Fin.cast count K)).resolved)
    (h : ∀ K, ∀ q ∈ D.cert.params, Checks s w (Fin.cast count K) (D.mesh.box K)
      (fun i p => ModeCoefficients.ofPieces (D.pieces q) (D.cert.period q) (D.bounds q)
        D.cert.weightFn D.azimuthOrder i p) (D.charges (some K))) :
    ∀ K, ∀ q ∈ D.cert.params, IsLeafValues (D.mesh.box K) (D.mesh.resolved K)
      (fun i p => ModeCoefficients.ofPieces (D.pieces q) (D.cert.period q) (D.bounds q)
        D.cert.weightFn D.azimuthOrder i p) (D.charges (some K)) ((withLeaves s w count R).leaves K) := by
  intro K q hq
  rw [resolved K]
  exact (h K q hq).sound

end
end AlpogeBuckmaster.Translation.CellLeaf
