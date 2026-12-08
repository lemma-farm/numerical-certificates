import Certificate.AssemblyRowFunctionalNativeProjectionProgram
import Translation.AssemblyRowProjection
import Translation.AssemblyGammaNativeMoments
import Translation.AssemblyGammaNativeTail
import Translation.TreeCandidateProgramTools

namespace AlpogeBuckmaster.Translation.AssemblyRows.ProjectionProgram

open NumericalCertificates RealNode AssemblyGamma PlaneJoins MeasureTheory Matrix
open ComplexNode (CMat)
open Breakdown.CertCell Breakdown.CellCert.CellAnalysis
open TreeCandidate.Program (read readTuple read_pipeMaps read_pairKernel)
open TreeGauge (EntriesVanish productValue productValue_at)
open private flatten subtractIdentity from Certificate.AssemblyRowFunctionalNativeProjectionProgram
open private intMoment intMoment_eq from Translation.AssemblyGammaNativeMoments
open private pair_projectionPoly from Translation.AssemblyRowProjection

noncomputable section

def wallValues (K : CellBox) : Tuple Tensor Walls :=
  .cons (fun _ => K.r₁) (.cons (fun _ => K.r₂) (.cons (fun _ => K.z₁) (.cons (fun _ => K.z₂) .nil)))

private theorem weight_eq (K : CellBox) (axis : Bool) (h : axis = decide (K.r₁ = 0)) :
    (if axis then MvPolynomial.X 0 else 1 : Poly) = lineWeight K := by
  rw [h]
  by_cases hK : K.r₁ = 0 <;> simp [lineWeight, hK]

theorem gram_eval (K : CellBox) (valid : IsCellBox K) (d : ℕ) (axis : Bool)
    (h : axis = decide (K.r₁ = 0)) (o : Coord [powerCount d, powerCount d]) :
    ((gram d axis).eval (wallValues K)).get .here o =
      projectionGram K d ((projectionIndex d).symm (o 0)) ((projectionIndex d).symm (o 1)) := by
  let a := (projectionIndex d).symm (o 0)
  let b := (projectionIndex d).symm (o 1)
  let shift : ℕ := if axis then 1 else 0
  let r := a.1.val + b.1.val + shift
  let z := a.2.val + b.2.val
  have ra : ((o 0).val : ℤ) / ((d+1 : ℕ) : ℤ) = (a.1.val : ℤ) := (Int.natCast_div _ _).symm
  have rb : ((o 1).val : ℤ) / ((d+1 : ℕ) : ℤ) = (b.1.val : ℤ) := (Int.natCast_div _ _).symm
  have za : ((o 0).val : ℤ) % ((d+1 : ℕ) : ℤ) = (a.2.val : ℤ) := (Int.natCast_mod _ _).symm
  have zb : ((o 1).val : ℤ) % ((d+1 : ℕ) : ℤ) = (b.2.val : ℤ) := (Int.natCast_mod _ _).symm
  have hs : (if axis then (1 : ℤ) else 0) = (shift : ℤ) := by cases axis <;> rfl
  have moment : projectionGram K d a b =
      (EnergyLeaf.powerMoment K.r₁ K.r₂ r * EnergyLeaf.powerMoment K.z₁ K.z₂ z : ℝ) := by
    rw [projectionGram_eq K valid]
    change (∫ p in K.rect, (K.lineWeightFn p : ℂ) * projectionMonomial b p *
      starRingEnd ℂ (projectionMonomial a p)) = _
    trans ∫ p in K.rect, (1 : ℂ) * (p.1 : ℂ)^r * (p.2 : ℂ)^z
    · apply integral_congr_ae
      filter_upwards with p
      have weight : (K.lineWeightFn p : ℂ) = (p.1 : ℂ)^shift := by
        rw [CellBox.lineWeightFn, ← lineWeight_at, ← weight_eq K axis h]
        cases axis <;> simp [shift, atPoint]
      rw [weight]
      simp only [projectionMonomial, map_mul, map_pow, Complex.conj_ofReal, r, z, pow_add]
      ring
    · simpa only [one_mul] using EnergyLeaf.integral_rect_monomial valid (1 : ℂ) r z
  change (∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [],
      ((intMoment K.r₁ K.r₂ (((o 0).val : ℤ) / (↑(d+1 : ℕ)) +
          ((o 1).val : ℤ) / (↑(d+1 : ℕ)) + (if axis then 1 else 0)) *
        intMoment K.z₁ K.z₂ (((o 0).val : ℤ) % (↑(d+1 : ℕ)) +
          ((o 1).val : ℤ) % (↑(d+1 : ℕ))) : ℝ) : ℂ)) = _
  simp only [ra, rb, za, zb, hs, ← Int.natCast_add, intMoment_eq]
  simpa [Coord] using moment.symm

private theorem flatten_eval {d : ℕ} (x : Tensor (PolyColumns 1 1 d)) (o : Coord [powerCount d, 1]) :
    read (flatten d) x o =
      x (coeffCoord 0 0 ((projectionIndex d).symm (o 0)).1 ((projectionIndex d).symm (o 0)).2) := by
  let f (p : ProjectionPower d) : ℂ :=
    gate (k := .complex) (o 0).val (projectionIndex d p).val * x (coeffCoord 0 0 p.1 p.2)
  change (∑ u : Coord [1,1,d+1,d+1], gate (k := .complex) (o 0).val
    (Int.toNat (((u 3).val : ℤ) + (d+1 : ℕ) * (u 2).val)) * x u) = _
  rw [sum_coeffs]
  change (∑ i : Fin 1, ∑ j : Fin 1, ∑ a : Fin (d+1), ∑ b : Fin (d+1),
      gate (k := .complex) (o 0).val
        (Int.toNat ((b.val : ℤ) + (d+1 : ℕ) * a.val)) * x (coeffCoord i j a b)) = _
  simp only [← Int.natCast_mul, ← Int.natCast_add, Int.toNat_natCast, Fintype.sum_unique]
  change (∑ a : Fin (d+1), ∑ b : Fin (d+1), f (a,b)) = _
  rw [← Fintype.sum_prod_type f, ← (projectionIndex d).symm.sum_comp f]
  let i : Fin (powerCount d) := o 0
  have hi (j : Fin (powerCount d)) : (o 0).val = j.val ↔ i = j := Fin.ext_iff.symm
  simp only [f, Equiv.apply_symm_apply, gate_complex, hi, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rfl

private theorem pairCoord_eta {m n : ℕ} (o : Coord [m,n]) : pairCoord (o 0) (o 1) = o := by
  funext t
  exact Fin.cases rfl (fun t => Fin.cases rfl (fun t => t.elim0) t) t

private theorem subtractIdentity_at {n : ℕ} (x : Tensor (CMat n n)) (i j : Fin n) :
    read (subtractIdentity n) x (pairCoord i j) =
      x (pairCoord i j) - if i = j then 1 else 0 := by
  change (∑ o : Coord [n,n], (x o - gate (k := .complex) i.val j.val) *
    gate (k := .complex) i.val (o 0).val * gate (k := .complex) j.val (o 1).val) = _
  rw [sumMatrix]
  change (∑ u : Fin n, ∑ v : Fin n, (x (pairCoord u v) - gate (k := .complex) i.val j.val) *
    gate (k := .complex) i.val u.val * gate (k := .complex) j.val v.val) = _
  simp [gate_complex, ← Fin.ext_iff, mul_ite]

/-- The low polynomial uses the exponents of its gathered physical coefficient table. -/
def readLow {d : ℕ} (x : Tensor (PolyColumns 1 1 d)) (p : ProjectionPower d) : ℂ :=
  x (coeffCoord 0 0 p.1 p.2)

def readInverse {d : ℕ} (x : Tensor (CMat (powerCount d) (powerCount d))) :
    Matrix (ProjectionPower d) (ProjectionPower d) ℂ :=
  fun a b => x (pairCoord (projectionIndex d a) (projectionIndex d b))

private theorem physicalLow_at (x : Tensor (PolyColumns 1 1 d)) (p : ℝ × ℝ) :
    atPoint p (polynomialColumns x 0 0) = projectionPoly (readLow x) p := by
  simp [polynomialColumns, projectionPoly, Fintype.sum_prod_type, readLow, projectionMonomial, mul_assoc]

/-- The actual coefficient contraction is the paper's weighted normal residual. -/
theorem normalMap_eval {P : TensorTy} {d e : ℕ} (source : TensorMap [P] [PolyColumns 1 1 d])
    (low : TensorMap [P] [PolyColumns 1 1 e]) (walls : TensorMap [P] Walls) (w : Tensor P)
    (K : CellBox) (valid : IsCellBox K) (axis : Bool) (hAxis : axis = decide (K.r₁ = 0))
    (hWalls : walls.eval (.cons w .nil) = wallValues K)
    (sourcePoly : CellPoly)
    (hSource : ∀ p ∈ K.rect, atPoint p (polynomialColumns (read source w) 0 0) = sourcePoly.eval K p)
    (o : Coord [powerCount e, 1]) :
    read (normalMap source low walls axis) w o =
      projectionLoad K sourcePoly e ((projectionIndex e).symm (o 0)) -
        (projectionGram K e *ᵥ readLow (read low w)) ((projectionIndex e).symm (o 0)) := by
  let F := read source w
  let G := read low w
  let out := ((tailColumns 1 1 d e false).eval (.cons F (.cons G .nil))).get .here
  let a := (projectionIndex e).symm (o 0)
  rw [normalMap, read_pipeMaps, flatten_eval]
  have readMoments :
      read (((source.pairMaps low).pipeMaps (tailColumns 1 1 d e false)).pairMaps walls
          |>.pipeMaps (normalMoments 1 1 (max (d+1) e) e axis)) w (coeffCoord 0 0 a.1 a.2)
        = finitePair K (lineWeight K) (polynomialColumns out 0 0) (monomial a.1.val a.2.val) := by
    unfold TreeCandidate.Program.read
    rw [TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval, hWalls,
      readTuple, read_pairKernel]
    change ((normalMoments 1 1 (max (d+1) e) e axis).eval
      (normalMomentInputs out K)).get .here (coeffCoord 0 0 a.1 a.2) = _
    rw [normalMoments_eval out K valid axis e, weight_eq K axis hAxis]
    rfl
  rw [readMoments]
  have tailPoly : polynomialColumns out 0 0 = polynomialColumns F 0 0 - polynomialColumns G 0 0 := by
    simpa only [polynomialColumns, Bool.false_eq_true, ite_false, one_mul] using
      tailColumns_physical F G false 0 0
  rw [tailPoly, finitePair_sub_left K valid]
  have testAt (p : ℝ × ℝ) : atPoint p (monomial a.1.val a.2.val) = projectionMonomial a p :=
    monomial_at a.1.val a.2.val p
  have pair {B : Poly} {b : ℝ × ℝ → ℂ} (hb : ∀ p ∈ K.rect, atPoint p B = b p) :
      finitePair K (lineWeight K) B (monomial a.1.val a.2.val) =
        K.pairOn K.lineWeightFn b (projectionMonomial a) := by
    rw [finitePair_eq K valid]
    apply setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc)
    intro p hp
    change atPoint p (lineWeight K) * atPoint p B *
      starRingEnd ℂ (atPoint p (monomial a.1.val a.2.val)) =
        (K.lineWeightFn p : ℂ) * b p * starRingEnd ℂ (projectionMonomial a p)
    simp only [hb p hp, testAt, lineWeight_at, CellBox.lineWeightFn]
  rw [pair hSource, pair (fun p _ => physicalLow_at G p), ← projectionLoad_eq K valid,
    pair_projectionPoly K valid]

/-- The inverse program multiplies the same gathered inverse and exact Gram before subtracting identity. -/
theorem inverseMap_eval {P : TensorTy} {d : ℕ}
    (inverse : TensorMap [P] [CMat (powerCount d) (powerCount d)]) (walls : TensorMap [P] Walls)
    (w : Tensor P) (K : CellBox) (valid : IsCellBox K) (axis : Bool)
    (hAxis : axis = decide (K.r₁ = 0)) (hWalls : walls.eval (.cons w .nil) = wallValues K)
    (o : Coord [powerCount d, powerCount d]) :
    read (inverseMap (d := d) inverse walls axis) w o =
      (readInverse (d := d) (read inverse w) * projectionGram K d)
        ((projectionIndex d).symm (o 0)) ((projectionIndex d).symm (o 1)) -
      (1 : Matrix (ProjectionPower d) (ProjectionPower d) ℂ)
        ((projectionIndex d).symm (o 0)) ((projectionIndex d).symm (o 1)) := by
  let G : Tensor (CMat (powerCount d) (powerCount d)) := ((gram d axis).eval (wallValues K)).get .here
  have hg : read (walls.pipeMaps (gram d axis)) w = G := by
    unfold TreeCandidate.Program.read
    rw [TensorMap.pipeMaps_eval, hWalls]
  obtain ⟨i, j, rfl⟩ : ∃ (i j : Fin (powerCount d)), pairCoord i j = o :=
    ⟨o 0, o 1, pairCoord_eta o⟩
  rw [inverseMap, read_pipeMaps, subtractIdentity_at, read_pairKernel, hg]
  change productValue (read inverse w) G (pairCoord i j) - (if i = j then 1 else 0) =
    (readInverse (d := d) (read inverse w) * projectionGram K d)
        ((projectionIndex d).symm i) ((projectionIndex d).symm j) -
      (1 : Matrix (ProjectionPower d) (ProjectionPower d) ℂ)
        ((projectionIndex d).symm i) ((projectionIndex d).symm j)
  rw [productValue_at]
  have elem (b : Fin (powerCount d)) : G (pairCoord b j) =
      projectionGram K d ((projectionIndex d).symm b) ((projectionIndex d).symm j) :=
    gram_eval K valid d axis hAxis _
  simp_rw [elem, Matrix.mul_apply, readInverse, ← (projectionIndex d).symm.sum_comp]
  simp [Matrix.one_apply, Equiv.apply_symm_apply]

theorem projectionChecks_of_pass {P : TensorTy} {d e : ℕ} (source : TensorMap [P] [PolyColumns 1 1 d])
    (low : TensorMap [P] [PolyColumns 1 1 e])
    (inverse : TensorMap [P] [CMat (powerCount e) (powerCount e)])
    (walls : TensorMap [P] Walls) (w : Tensor P) (K : CellBox) (valid : IsCellBox K)
    (axis : Bool) (hAxis : axis = decide (K.r₁ = 0)) (hWalls : walls.eval (.cons w .nil) = wallValues K)
    (sourcePoly : CellPoly)
    (hSource : ∀ p ∈ K.rect, atPoint p (polynomialColumns (read source w) 0 0) = sourcePoly.eval K p)
    (normal : EntriesVanish (read (normalMap source low walls axis) w))
    (inv : EntriesVanish (read (inverseMap (d := e) inverse walls axis) w)) :
    ProjectionChecks K sourcePoly e (readLow (read low w)) (readInverse (read inverse w)) :=
  ⟨(congrArg EntriesVanish (funext (normalMap_eval source low walls w K valid axis hAxis hWalls
      sourcePoly hSource))).mp normal,
    (congrArg EntriesVanish (funext (inverseMap_eval (d := e) inverse walls w K valid axis hAxis hWalls))).mp inv⟩

end
end AlpogeBuckmaster.Translation.AssemblyRows.ProjectionProgram
