import Certificate.CellLeafQuery
import Translation.CellCover

namespace AlpogeBuckmaster.Translation.CellLeafQuery
open NumericalCertificates RealNode Breakdown.CellCert.CellAnalysis
open TensorMap (pipeMaps_eval pairMaps_eval)
open private min_formula max_formula from Translation.CellCover
open private withInputs inputRefs liftRefs withBound withVars scalarSlot from NumericalCertificates.DSL
open private sumPositions lookup from NumericalCertificates.Real
noncomputable section

private def clipped (u : ℝ) : ℝ := min 1 (max 0 u)

private def interpolate (lo hi u : ℝ) : ℝ := lo + (hi-lo) * clipped u

def point (K : CellBox) (u v : ℝ) : ℝ × ℝ :=
  (interpolate K.r₁ K.r₂ u, interpolate K.z₁ K.z₂ v)

private def box (w : Tensor (Vec 4)) : CellBox :=
  ⟨w (vecCoord 0), w (vecCoord 1), w (vecCoord 2), w (vecCoord 3)⟩

def decodeBox (walls : TensorMap [P] [Vec 4]) (w : Tensor P) : CellBox :=
  box ((walls.eval (.cons w .nil)).get .here)

private def rawClip (u : ℝ) : ℝ :=
  let q := (0+u+Real.sqrt ((0-u)^2))/2
  (1+q-Real.sqrt ((1-q)^2))/2

private theorem rawClip_eq (u : ℝ) : rawClip u = clipped u := by
  unfold rawClip clipped
  rw [max_formula, min_formula]

private def gate (a : Coord [4]) (j : Fin 4) : ℝ :=
  ((if (a 0).val - (j.val : ℤ) = 0 then 1 else 0 : ℤ) : ℝ)

private theorem sum_scalar (x : ℝ) : (∑ _ : Coord [], x) = x := by simp [Coord]

private theorem project_eval (wall : Slot Γ (Vec 4)) (seed : Slot Γ R0) (lo hi : Fin 4)
    (env : Tuple Tensor Γ) (u : ℝ) (hu : env.get seed = fun _ => u) (o : Coord []) :
    (project wall seed lo hi).eval env o =
      interpolate (env.get wall (vecCoord lo)) (env.get wall (vecCoord hi)) u := by
  change (∑ a : Coord [4], ∑ b : Coord [],
    (gate a lo * (1-rawClip (env.get seed b)) + gate a hi * rawClip (env.get seed b)) * env.get wall a) = _
  rw [hu]
  simp only [rawClip_eq, sum_scalar]
  calc
    _ = (∑ a : Coord [4], gate a lo * env.get wall a) * (1-clipped u) +
        (∑ a : Coord [4], gate a hi * env.get wall a) * clipped u := by
      rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro a _
      ring
    _ = _ := by
      rw [show (∑ a : Coord [4], gate a lo * env.get wall a) =
        env.get wall (vecCoord lo) from sum_delta_vector_fin (env.get wall) lo,
        show (∑ a : Coord [4], gate a hi * env.get wall a) =
        env.get wall (vecCoord hi) from sum_delta_vector_fin (env.get wall) hi]
      unfold interpolate
      ring

private def rawFactor (lo r : ℝ) : ℝ := lo/lo*r + (1-lo/lo)*(r/r)

private theorem radialFactor_eval (wall : Slot Γ (Vec 4)) (r : Slot Γ R0)
    (env : Tuple Tensor Γ) (x : ℝ) (hr : env.get r = fun _ => x) (o : Coord []) :
    (radialFactor wall r).eval env o = rawFactor (env.get wall (vecCoord 0)) x := by
  change (∑ a : Coord [4], ∑ b : Coord [],
    gate a 0 * rawFactor (env.get wall a) (env.get r b)) = _
  rw [hr]
  simp only [sum_scalar]
  exact sum_delta_vector_fin (fun i => rawFactor (env.get wall i) x) 0

private theorem rawFactor_rHat (K : CellBox) (p : ℝ × ℝ) :
    rawFactor K.r₁ p.1 = CellScalars.rHat K p := by
  by_cases axis : K.r₁ = 0 <;> simp [rawFactor, CellScalars.rHat, CellBox.lineWeight, axis]

def seeds (u v : ℝ) : Tuple Tensor [R0,R0] :=
  .cons (fun _ => u) (.cons (fun _ => v) .nil)

private theorem coordinates_eval (w : Tensor (Vec 4)) (u v : ℝ) :
    let K := box w
    let p := point K u v
    coordinates.eval (.cons w (seeds u v)) =
      .cons (fun _ => p.1) (.cons (fun _ => p.2) (.cons (fun _ => CellScalars.rHat K p) .nil)) := by
  intro K p
  let env := Tuple.cons w (seeds u v)
  let r := (project .here (.next .here) 0 1).eval env
  let envR := Tuple.cons r env
  let z := (project (.next .here) (.next (.next (.next .here))) 2 3).eval envR
  let envZ := Tuple.cons z envR
  let hat := (radialFactor (.next (.next .here)) (.next .here)).eval envZ
  have hr : r = fun _ => p.1 := by
    funext o
    exact project_eval .here (.next .here) 0 1 env u rfl o
  have hz : z = fun _ => p.2 := by
    funext o
    exact project_eval (.next .here) (.next (.next (.next .here))) 2 3 envR v rfl o
  have hh : hat = fun _ => CellScalars.rHat K p := by
    funext o
    exact (radialFactor_eval (.next (.next .here)) (.next .here) envZ p.1 hr o).trans (rawFactor_rHat K p)
  change (Tuple.cons (F := Tensor) (a := R0) r (.cons z (.cons hat .nil))) = _
  rw [hr, hz, hh]

/-- All query outputs use the same four walls, and the radial factor is the
paper's exact expression even at radius zero. -/
theorem query_eval (walls : TensorMap [P] [Vec 4]) (w : Tensor P) (u v : ℝ) :
    let K := decodeBox walls w
    let p := point K u v
    (query walls).eval (.cons w (seeds u v)) =
      .cons (fun _ => p.1) (.cons (fun _ => p.2) (.cons (fun _ => CellScalars.rHat K p) .nil)) := by
  intro K p
  rw [query, pipeMaps_eval, pairMaps_eval, pipeMaps_eval]
  let t := walls.eval (.cons w .nil)
  have one : t = .cons (t.get .here) .nil := by
    cases t with | cons walls tail => cases tail; rfl
  change coordinates.eval (t.append (seeds u v)) = _
  rw [one]
  exact coordinates_eval (t.get .here) u v

private theorem clipped_mem (u : ℝ) : clipped u ∈ Set.Icc 0 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

private theorem interpolate_mem {lo hi : ℝ} (h : lo ≤ hi) (u : ℝ) :
    interpolate lo hi u ∈ Set.Icc lo hi := by
  have bounds := clipped_mem u
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr h) bounds.1)
  · have cap := mul_le_mul_of_nonneg_left bounds.2 (sub_nonneg.mpr h)
    unfold interpolate
    linarith

private theorem interpolate_surjective {lo hi x : ℝ} (h : x ∈ Set.Icc lo hi) :
    ∃ u, interpolate lo hi u = x := by
  rcases eq_or_lt_of_le (h.1.trans h.2) with eq | lt
  · have same : x = lo := le_antisymm (h.2.trans_eq eq.symm) h.1
    exact ⟨0, by simp [interpolate, eq, same]⟩
  · have gap := sub_pos.mpr lt
    let u := (x-lo)/(hi-lo)
    have lower : 0 ≤ u := div_nonneg (sub_nonneg.mpr h.1) gap.le
    have upper : u ≤ 1 := (div_le_iff₀ gap).mpr (by simpa only [one_mul, sub_le_sub_iff_right] using h.2)
    refine ⟨u, ?_⟩
    rw [interpolate, clipped, max_eq_right lower, min_eq_right upper]
    dsimp only [u]
    field_simp [gap.ne']
    ring

theorem point_mem_rect (K : CellBox) (hr : K.r₁ ≤ K.r₂) (hz : K.z₁ ≤ K.z₂) (u v : ℝ) :
    point K u v ∈ K.rect :=
  ⟨interpolate_mem hr u, interpolate_mem hz v⟩

theorem exists_point (K : CellBox) {p : ℝ × ℝ} (hp : p ∈ K.rect) :
    ∃ u v, point K u v = p := by
  obtain ⟨u, hu⟩ := interpolate_surjective hp.1
  obtain ⟨v, hv⟩ := interpolate_surjective hp.2
  exact ⟨u, v, Prod.ext hu hv⟩

/-- The image is the entire closed rectangle, including collapsed intervals
and cells consisting of a single point. -/
theorem range_eq_rect (K : CellBox) (hr : K.r₁ ≤ K.r₂) (hz : K.z₁ ≤ K.z₂) :
    Set.range (fun uv : ℝ × ℝ => point K uv.1 uv.2) = K.rect := by
  ext p
  constructor
  · rintro ⟨⟨u,v⟩, rfl⟩
    exact point_mem_rect K hr hz u v
  · intro hp
    obtain ⟨u, v, h⟩ := exists_point K hp
    exact ⟨(u,v), h⟩

theorem maskMargin_eval (r m ε : ℝ) :
    maskMargin.eval (.cons (fun _ => r) (.cons (fun _ => m) (.cons (fun _ => ε) .nil))) =
      .cons (fun _ => if r = 0 then ε else m) .nil := by
  let result := maskMargin.eval (.cons (fun _ => r) (.cons (fun _ => m) (.cons (fun _ => ε) .nil)))
  have shape : result = .cons (result.get .here) .nil := by
    cases result with | cons v tail => cases tail; rfl
  change result = _
  rw [shape]
  congr 1
  funext o
  dsimp only [result, maskMargin, withInputs, inputRefs, liftRefs, withBound, withVars, scalarSlot,
    Tuple.get]
  simp only [TensorMap.eval, Step.eval, selectTensors, sumPositions, lookup, Expr.eval, Tuple.get, Int.cast_one]
  by_cases h : r = 0 <;> simp [h, sum_scalar]

end
end AlpogeBuckmaster.Translation.CellLeafQuery
