import Certificate.WeightEnclosureNonnegative
import Auxiliary.WeightEnclosureCells
import Translation.WeightEnclosure

namespace AlpogeBuckmaster.Translation.WeightEnclosure
open NumericalCertificates RealNode Splines ComplexNode PlaneJoins
open Breakdown.CellCert.GivenFields Breakdown.CertCell.Instance
open TensorMap (pipeMaps pipeMaps_eval pairMaps pairMaps_eval)
noncomputable section

attribute [local irreducible] Region.Mem

private theorem max_formula (a b : ℝ) : (a+b+Real.sqrt ((a-b)^2))/2 = max a b := by
  rw [Real.sqrt_sq_eq_abs]
  rcases le_total a b with h|h
  · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
    ring

private def outside (u v : ℝ) : ℝ := max (max (-u) (u-1)) (max (-v) (v-1))

private theorem outside_nonpos (u v : ℝ) :
    outside u v ≤ 0 ↔ u ∈ Set.Icc 0 1 ∧ v ∈ Set.Icc 0 1 := by
  simp only [outside,max_le_iff,neg_nonpos,sub_nonpos,Set.mem_Icc]

def halfTests (t : Tensor (Vec (nt+1))) (x : Tensor (Vec (nx+1))) (ε u v : ℝ) :
    Tuple Tensor (HalfTests nt nx) :=
  .cons t (.cons x (.cons (fun _ => ε) (.cons (fun _ => u) (.cons (fun _ => v) .nil))))

private theorem unitExclusion_eval (c : Tensor (Coeffs nt nx dt dx)) (t : Tensor (Vec (nt+1)))
    (x : Tensor (Vec (nx+1))) (ε u v : ℝ) :
    (unitExclusion nt nx dt dx).eval (.cons c (halfTests t x ε u v)) =
      .cons (fun _ => outside u v) (.cons (fun _ => ε) .nil) := by
  let mx (a b : ℝ) := (a+b+Real.sqrt ((a-b)^2))/2
  change Tuple.cons (F := Tensor) (a := R0) (fun _ => ∑ _ : Coord [], ∑ _ : Coord [],
    mx (mx (-u) (u-1)) (mx (-v) (v-1))) (.cons (fun _ => ε) .nil : Tuple Tensor [R0]) = _
  simp [mx, max_formula, outside, Coord]

private theorem nonnegativeRows_eval (a : Tensor (CMat nt nx)) (o ε : ℝ) (i : Fin nt) (j : Fin nx) :
    ((nonnegativeRows nt nx).eval (.cons a (.cons (fun _ => o) (.cons (fun _ => ε) .nil)))).get .here
      (pairCoord i j) = max o ((a (pairCoord i j)).re+ε) := by
  change (∑ b : Coord [nt,nx], ∑ _ : Coord [], ∑ _ : Coord [],
    (o + ((a b).re+ε) + Real.sqrt ((o - ((a b).re+ε))^2))/2 *
      gate (k := .real) i.val (b 0).val * gate (k := .real) j.val (b 1).val) = _
  simp only [max_formula, show ∀ a : ℝ, (∑ _ : Coord [], a) = a from fun a => by simp [Coord]]
  rw [sumMatrix]
  change (∑ r : Fin nt, ∑ z : Fin nx, max o ((a (pairCoord r z)).re+ε) *
    gate (k := .real) i.val r.val * gate (k := .real) j.val z.val) = _
  simp [gate_real_fin, mul_ite]

private theorem singleton (b : Tuple Tensor [t]) : b = .cons (b.get .here) .nil := by
  cases b with | cons v tail => cases tail; rfl

private theorem half_nonnegative_eval (t : Tensor (Vec (nt+1))) (x : Tensor (Vec (nx+1)))
    (c : Tensor (Coeffs nt nx dt dx)) (ε u v : ℝ) (i : Fin nt) (j : Fin nx)
    (pass : (halfNonnegative nt nx dt dx).Mem c (halfTests t x ε u v)) :
    0 < max (outside u v) ((((evalCells nt nx dt dx).eval (.cons c (.cons t (.cons x
      (.cons (fun _ => u) (.cons (fun _ => v) .nil)))))).get .here (pairCoord i j)).re + ε) := by
  let cells := (evalCells nt nx dt dx).eval (.cons c (.cons t (.cons x
    (.cons (fun _ => u) (.cons (fun _ => v) .nil)))))
  unfold Region.Mem at pass
  change allPositive [[nt,nx]] (((halfNonnegative nt nx dt dx).residuals).eval
    (.cons c (halfTests t x ε u v))) at pass
  simp only [halfNonnegative, pipeMaps_eval, pairMaps_eval, unitExclusion_eval] at pass
  change allPositive [[nt,nx]] ((nonnegativeRows nt nx).eval
    (cells.append (.cons (fun _ => outside u v) (.cons (fun _ => ε) .nil)))) at pass
  rw [singleton cells] at pass
  have p := pass.1 (pairCoord i j)
  change 0 < ((nonnegativeRows nt nx).eval (.cons (cells.get .here)
    (.cons (fun _ => outside u v) (.cons (fun _ => ε) .nil)))).get .here (pairCoord i j) at p
  rw [nonnegativeRows_eval] at p
  exact p

theorem halfNonnegative_of_pass (t : Tensor (Vec (nt+1))) (x : Tensor (Vec (nx+1)))
    (c : Tensor (Coeffs nt nx dt dx)) (h : IsTensorMesh (decodeHalf t x c).mesh)
    (pass : ∀ ε > 0, ∀ u v, (halfNonnegative nt nx dt dx).Mem c (halfTests t x ε u v)) :
    ∀ r z, r ∈ Set.Icc 0 1 → z ∈ Set.Icc 0 1 → 0 ≤ ((decodeHalf t x c).evalHalf r z).re := by
  intro r z hr hz
  obtain ⟨i,j,u,v,hu,hv,eval⟩ := exists_evalCells_evalHalf t x c h r z hr hz
  have hout := (outside_nonpos u v).2 ⟨hu,hv⟩
  apply (nonnegative_iff_positive_slack _).2
  intro ε he
  have p := half_nonnegative_eval t x c ε u v i j (pass ε he u v)
  rw [eval] at p
  exact (lt_max_iff.mp p).resolve_left (not_lt.mpr hout)

def signTests (ε u v : ℝ) : Tuple Tensor SignTests :=
  .cons (fun _ => ε) (.cons (fun _ => u) (.cons (fun _ => v) .nil))

def scalarTables (s : ScalarBlock width) (w : Tensor (CVec width)) :
    Tuple Tensor (ScalarInputs s) :=
  (JoinedScalar.unpack s.radial s.upper s.lower s.radialDegree s.upperDegree s.lowerDegree).eval
    (.cons (scalarData s w) (slack 0))

theorem scalar_decode_eq (s : ScalarBlock width) (w : Tensor (CVec width)) (d : ℕ) :
    let b := scalarTables s w
    decodeScalar s d w = PlaneJoins.decode d (b.get .here) (b.get (.next .here))
      (b.get (.next (.next .here))) (b.get (.next (.next (.next .here))))
      (b.get (.next (.next (.next (.next .here))))) := rfl

theorem scalarTables_slack (s : ScalarBlock width) (w : Tensor (CVec width)) (ε : Tensor R0) :
    let b := scalarTables s w
    (JoinedScalar.unpack s.radial s.upper s.lower s.radialDegree s.upperDegree s.lowerDegree).eval
      (.cons (scalarData s w) (.cons ε .nil)) =
      .cons (b.get .here) (.cons (b.get (.next .here)) (.cons (b.get (.next (.next .here)))
        (.cons (b.get (.next (.next (.next .here)))) (.cons (b.get (.next (.next (.next (.next .here)))))
          (.cons ε .nil))))) := rfl

private theorem scalarSignArgs_eval (s : ScalarBlock width) (w : Tensor (CVec width)) (ε u v : ℝ) :
    let b := scalarTables s w
    (scalarSignArgs s).eval (.cons w (signTests ε u v)) =
      .cons (b.get .here) (.cons (b.get (.next .here)) (.cons (b.get (.next (.next .here)))
        (.cons (b.get (.next (.next (.next .here)))) (.cons (b.get (.next (.next (.next (.next .here)))))
          (signTests ε u v))))) := by
  intro b
  simp only [scalarSignArgs,pipeMaps_eval,pairMaps_eval]
  let unpack := JoinedScalar.unpack s.radial s.upper s.lower s.radialDegree s.upperDegree s.lowerDegree
  change ((unpack.eval ((scalarArgs s).eval (.cons w (slack ε)))).append
    (.cons (fun _ => u) (.cons (fun _ => v) .nil) : Tuple Tensor [R0,R0])) = _
  rw [show slack ε = .cons (fun _ => ε) .nil from rfl,scalarArgs_eval]
  rfl

attribute [local irreducible] scalarTables halfNonnegative evalCells

/-- Both halves of the same packed joined scalar are nonnegative at every
chart point covered by the paper's clamped cell selector. -/
theorem scalar_nonnegative_of_checks (s : ScalarBlock width) (w : Tensor (CVec width)) (d a : ℕ)
    (join : IsJoinedScalar a (decodeScalar s d w))
    (pass : ∀ ε > 0, ∀ u v, (scalarSignCheck s).Mem w (signTests ε u v)) :
    HasNonnegValues (decodeScalar s d w) := by
  let b := scalarTables s w
  let t := b.get .here
  let xu := b.get (.next .here)
  let xl := b.get (.next (.next .here))
  let upper := b.get (.next (.next (.next .here)))
  let lower := b.get (.next (.next (.next (.next .here))))
  have upPass (ε : ℝ) (he : 0 < ε) (u v : ℝ) :
      (halfNonnegative s.radial s.upper s.radialDegree s.upperDegree).Mem upper (halfTests t xu ε u v) := by
    have h := (Region.inter_mem _ _ _ _).1 (pass ε he u v) |>.1
    unfold Region.Mem at h ⊢
    simp only [scalarSignUpper,pipeMaps_eval,scalarSignArgs_eval] at h
    exact h
  have loPass (ε : ℝ) (he : 0 < ε) (u v : ℝ) :
      (halfNonnegative s.radial s.lower s.radialDegree s.lowerDegree).Mem lower (halfTests t xl ε u v) := by
    have h := (Region.inter_mem _ _ _ _).1 (pass ε he u v) |>.2
    unfold Region.Mem at h ⊢
    simp only [scalarSignLower,pipeMaps_eval,scalarSignArgs_eval] at h
    exact h
  rw [scalar_decode_eq] at join ⊢
  intro r z hr₀ hr₁ hz₀ hz₁
  exact ⟨halfNonnegative_of_pass t xu upper join.upper.mesh upPass r z ⟨hr₀,hr₁⟩ ⟨hz₀,hz₁⟩,
    halfNonnegative_of_pass t xl lower join.lower.mesh loPass r z ⟨hr₀,hr₁⟩ ⟨hz₀,hz₁⟩⟩

end
end AlpogeBuckmaster.Translation.WeightEnclosure
