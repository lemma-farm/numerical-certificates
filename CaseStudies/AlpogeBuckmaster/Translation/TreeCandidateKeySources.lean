import Translation.TreeCandidateStaticPlan
import Translation.TreeGaugeReal

namespace AlpogeBuckmaster.Translation.TreeCandidate.Static
open NumericalCertificates RealNode Breakdown.CertCell
open Breakdown.CellCert.CellCoordinates Breakdown.CellCert.CellFormula
open CellCalculusRecord (FiniteLayout NativeVar project)
noncomputable section

/-- A dictionary entry either addresses a native cell datum or reads a face
or point from the shared tensor. Faces use the canonical unweighted basis
of their physical interval in every degree. -/
inductive KeySource (P : TensorTy) (s : RowShift.Layout n) where
  | datum (cell : Fin n) (a : NativeVar s cell)
  | velocity (mode : ℤ) (radial : Bool) (face : TensorMap [P] [Vec 3]) (component : Fin 3) (degree : ℕ)
  | gradient (mode : ℤ) (radial : Bool) (face : TensorMap [P] [Vec 3]) (component : Fin 3) (degree : ℕ)
  | pressure (mode : ℤ) (radial : Bool) (face : TensorMap [P] [Vec 3]) (degree : ℕ)
  | corner (mode : ℤ) (point : TensorMap [P] [Vec 2]) (component : Fin 3)
  | stream (point : TensorMap [P] [Vec 2])
  | privateKey

variable {s : RowShift.Layout n} (l : FiniteLayout P s k) (w : Tensor P)

private def coord (v : TensorMap [P] [Vec d]) (w : Tensor P) (i : Fin d) : ℝ :=
  project v w (vecCoord i)

/-- Interpret a native datum address in the actual closed-pin cell record. -/
def paperDatum (D : CellLayerData k C e m) (same : l.toLayout.mesh w = D.mesh)
    (K : Fin n) (a : NativeVar s K) : TreeGauge.SkeletonRow (l.decodeWithPins w D same) := by
  cases D with
  | mk cert pieces bounds given givenHess givenLabels azimuthOrder mesh rows model modelErrors charges
      pinValues actuatorValues coercivity formCoercivity pinWeight =>
    dsimp at same
    subst mesh
    exact ⟨K, cast (l.toLayout.cellVar_eq w K).symm a⟩

def KeySource.read (D : CellLayerData k C e m) (same : l.toLayout.mesh w = D.mesh) : KeySource P s → SkeletonKey
  | .datum K a =>
    TreeGauge.rowKey (l.decodeWithPins w D same) (paperDatum l w D same K a)
  | .velocity m r v a d =>
    .velocity m r (coord v w 0) (coord v w 1) (coord v w 2)
      (CellCalculusLayout.intervalCoef (coord v w 1) (coord v w 2)) a d
  | .gradient m r v a d =>
    .gradient m r (coord v w 0) (coord v w 1) (coord v w 2)
      (CellCalculusLayout.intervalCoef (coord v w 1) (coord v w 2)) a d
  | .pressure m r v d =>
    .pressure m r (coord v w 0) (coord v w 1) (coord v w 2)
      (CellCalculusLayout.intervalCoef (coord v w 1) (coord v w 2)) d
  | .corner m v a => .corner m (coord v w 0, coord v w 1) a
  | .stream v => .stream (coord v w 0, coord v w 1)
  | .privateKey => .private_

/-- The key layout contributes its azimuth order to the paper's row conditions. -/
structure KeyTable (P : TensorTy) (s : RowShift.Layout n) (keys : ℕ) where
  dictionary : Fin keys → KeySource P s
  layoutCell : Fin n
  layoutLabel : ℤ × ℤ

def KeyTable.layout (q : KeyTable P s keys) : CellLayout :=
  CellCalculusLayout.layout s (l.toLayout.rowData w) q.layoutCell q.layoutLabel

theorem KeyTable.order (q : KeyTable P s keys) : (q.layout l w).order = s.rows.azimuthOrder := rfl

def KeyTable.values (plan : Plan l) (q : KeyTable P s plan.keys)
    (D : CellLayerData k C e m) (same : l.toLayout.mesh w = D.mesh) : plan.KeyValues where
  dictionary i := (q.dictionary i).read l w D same
  keyLayout := q.layout l w


end
end AlpogeBuckmaster.Translation.TreeCandidate.Static
