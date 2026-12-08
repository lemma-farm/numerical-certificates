import bridge.Layout
import bridge.Path
import NonUniqueEuler.Verify.Comp.Grid

namespace NonUniqueEuler.Verify.Contract

/-- Fixed analytic source enclosures and step widths for the Euler profile.
The universal trajectory obligations use these data as constants in their
expressions and quantify over the test points for the proposed witness. -/
def profileGrid : Grid := Grid.build 128 8 16

private theorem length_buildSteps (p N : Nat) :
    ∀ (points : List Dy) (g : Ball), (buildSteps p N points g).length = points.length - 1
  | [], _ => rfl
  | [_], _ => rfl
  | s₀ :: s₁ :: rest, g => by
    change (buildSteps p N (s₁ :: rest) (mkStep p N s₀ s₁ g).g1).length + 1 =
      (s₀ :: s₁ :: rest).length - 1
    rw [length_buildSteps]
    simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
/-- The length depends only on the rounded grid points. -/
@[simp] theorem profileGrid_length : profileGrid.steps.length = 360 := by
  change (buildSteps 128 16 (gridPts 8) (gamma0 128)).length = 360
  rw [length_buildSteps]
  decide +kernel

/-- The finite incidence data for one cover. Only addresses and discrete
choices live here. Every real or rational bound is read from the master tensor. -/
structure RunLayout (l : Layout) where
  size : Nat
  cell : Fin size → Fin l.cells
  segments : Fin size → Nat
  path : (c : Fin size) → Path.Layout (segments c)
  vertex : (c : Fin size) → Fin (segments c + 1) → Fin l.vertices
  segmentQuery : (c : Fin size) → Fin (segments c) → Fin l.queries
  junctionQuery : (c : Fin size) → Fin (segments c) → Fin l.queries
  below : (c : Fin size) → Fin (segments c) → Bool

/-- A segment and a junction use the same kind of spectral query. A junction
uses one vertex twice and tests the strict imaginary sign at that point. -/
structure SpectralQuery (l : Layout) where
  cell : Fin l.cells
  first : Fin l.vertices
  last : Fin l.vertices
  id : Fin l.queries
  sign : ContourDSL.SegmentSign

def RunLayout.segment {l : Layout} (r : RunLayout l) (c : Fin r.size)
    (i : Fin (r.segments c)) : SpectralQuery l :=
  ⟨r.cell c, r.vertex c i.castSucc, r.vertex c i.succ, r.segmentQuery c i, (r.path c).sign i⟩

def RunLayout.junction {l : Layout} (r : RunLayout l) (c : Fin r.size)
    (i : Fin (r.segments c)) : SpectralQuery l :=
  ⟨r.cell c, r.vertex c i.castSucc, r.vertex c i.castSucc, r.junctionQuery c i,
    if r.below c i then .below else .above⟩

/-- Layouts may refine the parameter and contour partitions. Every query
shares the Euler grid and uses the same order-16 Taylor model. -/
structure EulerLayout where
  cells : Nat
  vertices : Nat
  queries : Nat
  count : RunLayout ⟨cells, vertices, queries, 360, 16⟩
  gap : RunLayout ⟨cells, vertices, queries, 360, 16⟩

def EulerLayout.storage (l : EulerLayout) : Layout :=
  ⟨l.cells, l.vertices, l.queries, 360, 16⟩

theorem EulerLayout.storage_grid_steps (l : EulerLayout) :
    l.storage.steps = profileGrid.steps.length := profileGrid_length.symm

/-- The witness extent depends only on the three layout counts. -/
theorem EulerLayout.storage_slots (l : EulerLayout) :
    l.storage.slots = 6 * l.cells + l.vertices + 214577 * l.queries := by
  simp only [EulerLayout.storage, Layout.slots]
  omega

/-- One rank-one integer tensor, with two entries per rational witness field. -/
theorem EulerLayout.master_shape (l : EulerLayout) :
    (Master l.storage).shape = [2 * (6 * l.cells + l.vertices + 214577 * l.queries)] := by
  change [l.storage.slots * 2] = _
  rw [l.storage_slots, Nat.mul_comm]

end NonUniqueEuler.Verify.Contract
