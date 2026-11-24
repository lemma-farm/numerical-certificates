import Certificate.AssemblyRowFunctionalNativeProjectionProgramViews
import Translation.AssemblyRowFunctionalNativeProjectionProgram
import Translation.AssemblyRowFunctionalNativeProjection

namespace AlpogeBuckmaster.Translation.AssemblyRows.ProjectionProgram

open NumericalCertificates AssemblyGamma PlaneJoins
open ComplexNode (CMat)
open TreeCandidate.Program (read read_pipeMaps)
open private lowAddress AssemblyCellBlocks.Packed.readLow squareAddress AssemblyCellBlocks.Packed.readSquare below
  from Translation.AssemblyRowFunctionalNativeProjection
noncomputable section

/-- Use the four endpoints of the common cell record in the projection program. -/
theorem recordWalls_eq (l : CellCalculusRecord.Layout P shift k) (w : Tensor P)
    (mesh : Breakdown.CertCell.CellMesh) (same : l.mesh w = mesh) (K : Fin mesh.count) :
    (l.endpoints (K.cast (congrArg Breakdown.CertCell.CellMesh.count same).symm)).eval
      (.cons w .nil) = wallValues (mesh.box K) := by
  subst mesh
  exact l.endpoints_eq w K

private theorem gateFin {n : ℕ} (i j : Fin n) :
    gate (k := .complex) i.val j.val = if i = j then 1 else 0 := by
  simp only [gate_complex, Fin.ext_iff]

private theorem selectPower {side : ℕ} (a b : ℕ) (f : Fin side × Fin side → ℂ) :
    (∑ u : Fin side × Fin side,
      f u * gate (k := .complex) a u.1.val * gate (k := .complex) b u.2.val) =
      if h : a < side ∧ b < side then f (⟨a,h.1⟩,⟨b,h.2⟩) else 0 := by
  rw [Fintype.sum_prod_type]
  by_cases ha : a < side <;> by_cases hb : b < side
  · have eqA (i : Fin side) : a = i.val ↔ (⟨a,ha⟩ : Fin side) = i := by
      constructor
      · intro h; exact Fin.ext h
      · intro h; exact congrArg Fin.val h
    have eqB (i : Fin side) : b = i.val ↔ (⟨b,hb⟩ : Fin side) = i := by
      constructor
      · intro h; exact Fin.ext h
      · intro h; exact congrArg Fin.val h
    simp [gate_complex, eqA, eqB, ha, hb, mul_ite]
  · have neq (i : Fin side) : b ≠ i.val := fun h => hb (h ▸ i.isLt)
    simp [gate_complex, neq, hb]
  · have neq (i : Fin side) : a ≠ i.val := fun h => ha (h ▸ i.isLt)
    simp [gate_complex, neq, ha]
  · have neq (i : Fin side) : a ≠ i.val := fun h => ha (h ▸ i.isLt)
    simp [gate_complex, neq, ha]

theorem lowSlice_at {m r side d : ℕ} (x : Tensor ⟨.complex,[m,r,12,side,side]⟩)
    (mode : Fin m) (row : Fin r) (slot : Fin 12) (a b : Fin (d+1)) :
    read (lowSlice m r side d mode row slot) x (coeffCoord 0 0 a b) =
      AssemblyCellBlocks.Packed.readLow x mode row slot (a,b) := by
  change (∑ u : Coord [m,r,12,side,side],
      gate (k := .complex) (u 0).val mode.val * gate (k := .complex) (u 1).val row.val *
      gate (k := .complex) (u 2).val slot.val * x u *
      gate (k := .complex) a.val (u 3).val * gate (k := .complex) b.val (u 4).val) = _
  simp only [sum_coord_cons (n := m), sum_coord_cons (n := r), sum_coord_cons (n := 12), sumMatrix]
  change (∑ u : Fin m, ∑ i : Fin r, ∑ j : Fin 12, ∑ p : Fin side, ∑ q : Fin side,
      gate (k := .complex) u.val mode.val * gate (k := .complex) i.val row.val *
      gate (k := .complex) j.val slot.val * x (lowAddress u i j p q) *
      gate (k := .complex) a.val p.val * gate (k := .complex) b.val q.val) = _
  simp only [gateFin, ite_mul, zero_mul, one_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  let f (u : Fin side × Fin side) := x (lowAddress mode row slot u.1 u.2)
  simpa only [Fintype.sum_prod_type, f, AssemblyCellBlocks.Packed.readLow, below] using
    (selectPower a.val b.val f)

private def intGate (a b : ℤ) : ℂ := (((if a-b=0 then 1 else 0 : ℤ) : ℝ) : ℂ)

private theorem inverseAxisPick {side : ℕ} (a b : ℕ) (f : Fin (side*side) → ℂ) :
    (∑ v, f v * gate (k := .complex) a (v.val / side) * gate (k := .complex) b (v.val % side)) =
      if h : a < side ∧ b < side then f (finProdFinEquiv (⟨a,h.1⟩,⟨b,h.2⟩)) else 0 := by
  let e : (Fin side × Fin side) ≃ Fin (side*side) := finProdFinEquiv
  let g (v : Fin (side*side)) :=
    f v * gate (k := .complex) a (e.symm v).1.val * gate (k := .complex) b (e.symm v).2.val
  change (∑ v, g v) = _
  rw [← e.sum_comp g]
  simpa only [Function.comp_apply, g, Equiv.symm_apply_apply] using
    (selectPower a b (f ∘ e))

/-- The inverse gather preserves the two exponent indices even when the stored stride is larger. -/
theorem inverseSlice_at {m side d : ℕ} (x : Tensor ⟨.complex,[m,2,side*side,side*side]⟩)
    (mode : Fin m) (kind : Fin 2) (i j : Fin (powerCount d)) :
    read (inverseSlice m side d mode kind) x (pairCoord i j) =
      AssemblyCellBlocks.Packed.readSquare x mode kind
        ((projectionIndex d).symm i) ((projectionIndex d).symm j) := by
  let a := (projectionIndex d).symm i
  let b := (projectionIndex d).symm j
  change (∑ o : Coord [m,2,side*side,side*side],
      gate (k := .complex) (o 0).val mode.val * gate (k := .complex) (o 1).val kind.val *
      intGate ((i.val : ℤ) / ((d+1 : ℕ) : ℤ)) (((o 2).val : ℤ) / side) *
      intGate ((i.val : ℤ) % ((d+1 : ℕ) : ℤ)) (((o 2).val : ℤ) % side) *
      intGate ((j.val : ℤ) / ((d+1 : ℕ) : ℤ)) (((o 3).val : ℤ) / side) *
      intGate ((j.val : ℤ) % ((d+1 : ℕ) : ℤ)) (((o 3).val : ℤ) % side) * x o) =
        AssemblyCellBlocks.Packed.readSquare x mode kind a b
  simp only [← Int.natCast_div, ← Int.natCast_mod, sum_coord_cons (n := m), sum_coord_cons (n := 2),
    sumMatrix]
  change (∑ h : Fin m, ∑ k : Fin 2, ∑ u : Fin (side*side), ∑ v : Fin (side*side),
      gate (k := .complex) h.val mode.val * gate (k := .complex) k.val kind.val *
      gate (k := .complex) a.1.val (u.val / side) * gate (k := .complex) a.2.val (u.val % side) *
      gate (k := .complex) b.1.val (v.val / side) * gate (k := .complex) b.2.val (v.val % side) *
        x (squareAddress h k u v)) = _
  simp only [gateFin, ite_mul, zero_mul, one_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  trans (∑ u : Fin (side*side), (∑ v : Fin (side*side), x (squareAddress mode kind u v) *
      gate (k := .complex) b.1.val (v.val / side) * gate (k := .complex) b.2.val (v.val % side)) *
      gate (k := .complex) a.1.val (u.val / side) * gate (k := .complex) a.2.val (u.val % side))
  · simp only [Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    ring
  · rw [inverseAxisPick]
    by_cases h : a.1.val < side ∧ a.2.val < side
    · simp only [dite_eq_left h]
      rw [inverseAxisPick]
      simp [AssemblyCellBlocks.Packed.readSquare, below, h]
    · simp [AssemblyCellBlocks.Packed.readSquare, h]

end
end AlpogeBuckmaster.Translation.AssemblyRows.ProjectionProgram


namespace AlpogeBuckmaster.Translation.AssemblyCellBlocks.Packed

open NumericalCertificates Breakdown.CertCell Assembly
open CellCalculusRecord (FiniteLayout)
open AssemblyRows AssemblyRows.ProjectionProgram
open AssemblyGamma (PolyColumns)
open ComplexNode (CMat)
open TreeCandidate.Program (read read_pipeMaps)
open private AssemblyCellBlocks.Packed.readLow AssemblyCellBlocks.Packed.readSquare
  from Translation.AssemblyRowFunctionalNativeProjection
noncomputable section

/-- Gather the physical polynomial for one checked projection column. -/
def RowProjectionViews.lowMapFor {p : CellPlan n} (v : RowProjectionViews p P)
    (K : Fin n) (ι : p.modes K) (i : Fin (p.rows K)) (j : Fin 12) (d : ℕ) :
    TensorMap [P] [PolyColumns 1 1 d] :=
  (v.low K).pipeMaps (lowSlice _ _ _ d (p.modeIndex K ι) i j)

def RowProjectionViews.inverseMapFor {p : CellPlan n} (v : RowProjectionViews p P)
    (K : Fin n) (ι : p.modes K) (strain : Bool) (d : ℕ) :
    TensorMap [P] [CMat (powerCount d) (powerCount d)] :=
  (v.inverse K).pipeMaps (inverseSlice _ _ d (p.modeIndex K ι) (if strain then 0 else 1))

variable {D : CellLayerData k C e m} {shift : RowShift.Layout n} {p : CellPlan n}
variable {l : FiniteLayout P shift k} {w : Tensor P} {same : l.toLayout.mesh w = D.mesh}
local notation "Q" => l.withCharges w D same
local notation "R" => l.decodeWithPins w D same
local notation "L" => p.axes l w D same

theorem RowProjectionViews.lowMapFor_eq (v : RowProjectionViews p P) (W : Tables L)
    (actuator : Fin (Q).mesh.count → ℕ → ℝ → Breakdown.Space → Breakdown.Space)
    (K : Fin (Q).mesh.count) (i : Fin ((L).cell K).rows) (ι : (Q).mesh.resolved K)
    (j : Fin 12) (hi : ι.val ∈ ((L).cell K).modes) :
    let K' := K.cast (congrArg CellMesh.count same).symm
    let d := projectedDegree (R) K ι.val (decide (j.val < 9))
    ProjectionProgram.readLow (read (v.lowMapFor K' ⟨ι.val,hi⟩ i j d) w) =
      (v.tables l w same W actuator).low K i ι j := by
  intro K' d
  funext u
  unfold RowProjectionViews.lowMapFor ProjectionProgram.readLow
  rw [read_pipeMaps]
  erw [lowSlice_at]
  change _ = ((L).cell K).lookup
    (fun m => AssemblyCellBlocks.Packed.readLow (read (v.low K') w) m i j u) ι.val
  rw [CellAxes.lookup_of_mem _ _ _ hi]
  rfl

theorem RowProjectionViews.inverseMapFor_eq (v : RowProjectionViews p P) (W : Tables L)
    (actuator : Fin (Q).mesh.count → ℕ → ℝ → Breakdown.Space → Breakdown.Space)
    (K : Fin (Q).mesh.count) (ι : (Q).mesh.resolved K) (strain : Bool)
    (hi : ι.val ∈ ((L).cell K).modes) :
    let K' := K.cast (congrArg CellMesh.count same).symm
    let d := projectedDegree (R) K ι.val strain
    readInverse (d := d) (read (v.inverseMapFor K' ⟨ι.val,hi⟩ strain d) w) =
      (v.tables l w same W actuator).inverse K ι strain := by
  intro K' d
  ext u v'
  unfold RowProjectionViews.inverseMapFor readInverse
  rw [read_pipeMaps, inverseSlice_at, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  change _ = ((L).cell K).lookup
    (fun m => AssemblyCellBlocks.Packed.readSquare (read (v.inverse K') w) m (if strain then 0 else 1) u v') ι.val
  rw [CellAxes.lookup_of_mem _ _ _ hi]
  rfl

end
end AlpogeBuckmaster.Translation.AssemblyCellBlocks.Packed
