import Certificate.ModeCover
import Translation.ModeBounds

namespace AlpogeBuckmaster.Translation.ModeCover

open NumericalCertificates Breakdown.CertCell Breakdown.CertCell.TailBand

noncomputable section

abbrev scalarShapes (xs : List ℝ) : List Shape := xs.map fun _ => []

def scalarArgs : (xs : List ℝ) →
    Tuple Tensor ((scalarShapes xs).map fun s => ⟨.real,s⟩)
  | [] => .nil
  | x :: xs => .cons (fun _ => x) (scalarArgs xs)

theorem args_positive (xs : List ℝ) :
    allPositive (scalarShapes xs) (scalarArgs xs) ↔ ∀ x ∈ xs, 0 < x := by
  induction xs with
  | nil => change True ↔ _; simp
  | cons x xs ih =>
    change ((∀ _ : Coord [], 0 < x) ∧ allPositive (scalarShapes xs) (scalarArgs xs)) ↔ _
    rw [ih, List.forall_mem_cons]
    exact and_congr_left fun _ => ⟨fun h => h (fun i => Fin.elim0 i), fun h _ => h⟩

theorem weak_strict (weak strict : List ℝ) :
    (∀ ε : ℝ, 0 < ε → ∀ x ∈ weak.map (ε + ·) ++ strict, 0 < x) ↔
      (∀ x ∈ weak, 0 ≤ x) ∧ (∀ x ∈ strict, 0 < x) := by
  constructor
  · intro checked
    exact ⟨fun x hx => (nonnegative_iff_positive_slack x).2 fun ε hε => by
      simpa only [add_comm] using checked ε hε _ (List.mem_append_left _ (List.mem_map_of_mem hx)),
      fun x hx => checked 1 zero_lt_one x (List.mem_append_right _ hx)⟩
  · rintro ⟨hw, hs⟩ ε hε x hx
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact add_pos_of_pos_of_nonneg hε (hw y hy)
    · exact hs x hx

theorem weak_strict_args (weak strict : List ℝ) :
    (∀ ε : ℝ, 0 < ε →
      let xs := weak.map (ε + ·) ++ strict
      allPositive (scalarShapes xs) (scalarArgs xs)) ↔
      (∀ x ∈ weak, 0 ≤ x) ∧ (∀ x ∈ strict, 0 < x) := by
  simp only [args_positive]
  exact weak_strict weak strict

private theorem posPart_eq (x : ℝ) : (x + |x|) / 2 = max x 0 := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx, max_eq_left hx]
    ring
  · rw [abs_of_nonpos hx, max_eq_right hx]
    ring

private theorem negPart_eq (x : ℝ) : x - |x| = 2 * min x 0 := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx, min_eq_right hx]
    ring
  · rw [abs_of_nonpos hx, min_eq_left hx]
    ring

def exteriorPointArgs (a : PointCoef) (k : ℝ) (p : ℝ × ℝ) (g v c ε : ℝ) :=
  scalarArgs [a.hess,a.curlGrad,a.curl,a.grad,a.vel,a.cross,k,p.1,p.2,g,v,c,ε]

private theorem exteriorPoint_eval (a : PointCoef) (k : ℝ) (p : ℝ × ℝ) (g v c ε : ℝ) :
    exteriorPoint.eval (exteriorPointArgs a k p g v c ε) =
      scalarArgs (([a.hess, a.gradFloor k p.1-g,
        v-planeRadius p^2*max (-a.vel) 0, c-planeRadius p*a.cross] : List ℝ).map (ε + ·)) := by
  let gain (j : ℝ) := ∑ _ : Coord [], ∑ _ : Coord [],
    ((k-j+Real.sqrt ((k-j)^2))/2)^2/p.1^2
  let curl := ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [], (a.curl+a.curlGrad*gain 1)
  change scalarArgs [
    ∑ _ : Coord [], ∑ _ : Coord [], (ε+a.hess),
    ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [],
      (ε+a.grad+(curl-Real.sqrt (curl^2))+a.hess*gain 2-g),
    ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [],
      (ε+v-planeRadius p^2*((-a.vel+Real.sqrt (a.vel^2))/2)),
    ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [],
      (ε+c-planeRadius p*a.cross)] = _
  have av : ((-a.vel+|a.vel|)/2) = max (-a.vel) 0 := by simpa using posPart_eq (-a.vel)
  congr 1
  simp [Coord, Real.sqrt_sq_eq_abs, gain, posPart_eq, negPart_eq, av, curl,
    PointCoef.gradFloor, PointCoef.curlWithGain, mul_div_assoc]
  ring_nf
  simp

theorem exteriorPoint_iff (a : PointCoef) (k : ℝ) (p : ℝ × ℝ) (g v c : ℝ) :
    (∀ ε : ℝ, 0 < ε →
      allPositive [[],[],[],[]] (exteriorPoint.eval (exteriorPointArgs a k p g v c ε))) ↔
      0 ≤ a.hess ∧ g ≤ a.gradFloor k p.1 ∧
        planeRadius p^2*max (-a.vel) 0 ≤ v ∧ planeRadius p*a.cross ≤ c := by
  simp only [exteriorPoint_eval]
  refine (weak_strict_args [a.hess, a.gradFloor k p.1-g, v-planeRadius p^2*max (-a.vel) 0,
    c-planeRadius p*a.cross] []).trans ?_
  simp [sub_nonneg]

def chargedPointArgs (a : PointCoef) (ec : EntryCharges) (p : ℝ × ℝ) (k shift ε : ℝ) :=
  (ModeBounds.stretchArgs a ec p).append (scalarArgs [k,p.1,shift,ε])

private theorem chargedPoint_eval (a : PointCoef) (ec : EntryCharges) (p : ℝ × ℝ) (k shift ε : ℝ) :
    chargedPointTest.eval (chargedPointArgs a ec p k shift ε) =
      ModeBounds.pointTest.eval (ModeBounds.pointArgs (a.charged ec p) k p.1 shift ε) := by
  simp only [chargedPointTest, TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval]
  have stretch : pointStretchPart.eval (chargedPointArgs a ec p k shift ε) =
      ModeBounds.stretchArgs a ec p := rfl
  have rest : pointTestPart.eval (chargedPointArgs a ec p k shift ε) =
      scalarArgs [k,p.1,shift,ε] := rfl
  rw [stretch, rest, ModeBounds.withStretch_eval]
  rfl

theorem chargedPoint_iff (a : PointCoef) (ec : EntryCharges) (p : ℝ × ℝ) (k shift : ℝ) :
    (∀ ε : ℝ, 0 < ε → allPositive [[],[],[],[],[]]
      (chargedPointTest.eval (chargedPointArgs a ec p k shift ε))) ↔
      (a.charged ec p).PassesTest k p.1 shift := by
  simp only [chargedPoint_eval]
  exact ModeBounds.pointTest_iff _ _ _ _

def chargedExteriorArgs (a : PointCoef) (ec : EntryCharges) (p : ℝ × ℝ) (k g v c ε : ℝ) :=
  (ModeBounds.stretchArgs a ec p).append (scalarArgs [k,p.1,p.2,g,v,c,ε])

private theorem chargedExterior_eval (a : PointCoef) (ec : EntryCharges) (p : ℝ × ℝ) (k g v c ε : ℝ) :
    chargedExteriorPoint.eval (chargedExteriorArgs a ec p k g v c ε) =
      exteriorPoint.eval (exteriorPointArgs (a.charged ec p) k p g v c ε) := by
  simp only [chargedExteriorPoint, TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval]
  have stretch : exteriorStretchPart.eval (chargedExteriorArgs a ec p k g v c ε) =
      ModeBounds.stretchArgs a ec p := rfl
  have rest : exteriorTestPart.eval (chargedExteriorArgs a ec p k g v c ε) =
      scalarArgs [k,p.1,p.2,g,v,c,ε] := rfl
  rw [stretch, rest, ModeBounds.withStretch_eval]
  rfl

theorem chargedExterior_iff (a : PointCoef) (ec : EntryCharges) (p : ℝ × ℝ) (k g v c : ℝ) :
    (∀ ε : ℝ, 0 < ε → allPositive [[],[],[],[]]
      (chargedExteriorPoint.eval (chargedExteriorArgs a ec p k g v c ε))) ↔
      let a := a.charged ec p
      0 ≤ a.hess ∧ g ≤ a.gradFloor k p.1 ∧
        planeRadius p^2*max (-a.vel) 0 ≤ v ∧ planeRadius p*a.cross ≤ c := by
  simp only [chargedExterior_eval]
  exact exteriorPoint_iff _ _ _ _ _ _

def exteriorBudgetArgs (a g v upper c ε : ℝ) := scalarArgs [a,g,v,upper,c,ε]

private theorem exteriorBudget_eval (a g v upper c ε : ℝ) :
    exteriorBudget.eval (exteriorBudgetArgs a g v upper c ε) =
      scalarArgs (([v,c,upper-a,g-(v/a+c/Real.sqrt a)] : List ℝ).map (ε + ·) ++ [a]) := by
  change scalarArgs [
    ∑ _ : Coord [], ∑ _ : Coord [], (ε+v),
    ∑ _ : Coord [], ∑ _ : Coord [], (ε+c),
    ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [], (ε+upper-a),
    ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [],
      (ε+g-(v/a+c/Real.sqrt a)), a] = _
  congr 1
  simp [Coord, ← add_sub_assoc]

theorem exteriorBudget_iff (a g v upper c : ℝ) :
    (∀ ε : ℝ, 0 < ε →
      allPositive [[],[],[],[],[]] (exteriorBudget.eval (exteriorBudgetArgs a g v upper c ε))) ↔
      0 ≤ v ∧ 0 ≤ c ∧ a ≤ upper ∧ v/a+c/Real.sqrt a ≤ g ∧ 0 < a := by
  simp only [exteriorBudget_eval]
  refine (weak_strict_args [v,c,upper-a,g-(v/a+c/Real.sqrt a)] [a]).trans ?_
  simp [sub_nonneg, and_assoc]

def chargeCoverageArgs (ec : EntryCharges) (mc : ModeCharges) (i : ℤ × ℤ) (p : ℝ × ℝ) (ε : ℝ) :=
  scalarArgs [ec.stretchConst, ec.strain p, ec.meanGrad p, ec.waveGrad p, ec.length p,
    mc.curl i p, mc.product i p, mc.gradient i p, mc.length i p,ε]

private theorem chargeCoverage_eval (ec : EntryCharges) (mc : ModeCharges)
    (i : ℤ × ℤ) (p : ℝ × ℝ) (ε : ℝ) :
    chargeCoverage.eval (chargeCoverageArgs ec mc i p ε) =
      scalarArgs (([ec.stretchConst, ec.strain p-mc.curl i p, ec.meanGrad p-mc.product i p,
        ec.waveGrad p-mc.gradient i p, -|mc.length i p-ec.length p|] :
          List ℝ).map (ε + ·) ++ [ec.length p]) := by
  change scalarArgs [
    ∑ _ : Coord [], ∑ _ : Coord [], (ε+ec.stretchConst),
    ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [], (ε+ec.strain p-mc.curl i p),
    ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [], (ε+ec.meanGrad p-mc.product i p),
    ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [], (ε+ec.waveGrad p-mc.gradient i p),
    ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [], (ε-Real.sqrt ((mc.length i p-ec.length p)^2)),
    ec.length p] = _
  congr 1
  simp [Coord, Real.sqrt_sq_eq_abs, sub_eq_add_neg, add_assoc]

theorem chargeCoverage_iff (ec : EntryCharges) (mc : ModeCharges) (i : ℤ × ℤ) (p : ℝ × ℝ) :
    (∀ ε : ℝ, 0 < ε →
      allPositive [[],[],[],[],[],[]] (chargeCoverage.eval (chargeCoverageArgs ec mc i p ε))) ↔
      0 ≤ ec.stretchConst ∧ mc.curl i p ≤ ec.strain p ∧ mc.product i p ≤ ec.meanGrad p ∧
      mc.gradient i p ≤ ec.waveGrad p ∧ mc.length i p = ec.length p ∧ 0 < ec.length p := by
  simp only [chargeCoverage_eval]
  refine (weak_strict_args [ec.stretchConst,ec.strain p-mc.curl i p,ec.meanGrad p-mc.product i p,
    ec.waveGrad p-mc.gradient i p,-|mc.length i p-ec.length p|] [ec.length p]).trans ?_
  have h : 0 ≤ -|mc.length i p - ec.length p| ↔ mc.length i p = ec.length p := by
    rw [neg_nonneg, ← abs_eq_zero.trans sub_eq_zero]
    exact ⟨fun h => le_antisymm h (abs_nonneg _), fun h => h.le⟩
  simp [sub_nonneg, h, and_assoc]

def chargeDominanceArgs (ec other : EntryCharges) (p : ℝ × ℝ) (ε : ℝ) :=
  scalarArgs [ec.curlCharge p,ec.gradCharge p,ec.velCharge p,ec.stretchConst,
    other.curlCharge p,other.gradCharge p,other.velCharge p,other.stretchConst,ε]

private theorem chargeDominance_eval (ec other : EntryCharges) (p : ℝ × ℝ) (ε : ℝ) :
    chargeDominance.eval (chargeDominanceArgs ec other p ε) =
      scalarArgs (([other.curlCharge p-ec.curlCharge p, other.gradCharge p-ec.gradCharge p,
        other.velCharge p-ec.velCharge p, -|ec.stretchConst-other.stretchConst|] : List ℝ).map (ε + ·)) := by
  change scalarArgs [
    ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [], (ε+other.curlCharge p-ec.curlCharge p),
    ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [], (ε+other.gradCharge p-ec.gradCharge p),
    ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [], (ε+other.velCharge p-ec.velCharge p),
    ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [], (ε-Real.sqrt ((ec.stretchConst-other.stretchConst)^2))] = _
  congr 1
  simp [Coord, Real.sqrt_sq_eq_abs, sub_eq_add_neg, add_assoc]

theorem chargeDominance_iff (ec other : EntryCharges) (p : ℝ × ℝ) :
    (∀ ε : ℝ, 0 < ε → allPositive [[],[],[],[]]
      (chargeDominance.eval (chargeDominanceArgs ec other p ε))) ↔
      ec.curlCharge p ≤ other.curlCharge p ∧ ec.gradCharge p ≤ other.gradCharge p ∧
        ec.velCharge p ≤ other.velCharge p ∧ ec.stretchConst = other.stretchConst := by
  simp only [chargeDominance_eval]
  refine (weak_strict_args [other.curlCharge p-ec.curlCharge p,other.gradCharge p-ec.gradCharge p,
    other.velCharge p-ec.velCharge p,-|ec.stretchConst-other.stretchConst|] []).trans ?_
  have h : 0 ≤ -|ec.stretchConst-other.stretchConst| ↔ ec.stretchConst = other.stretchConst := by
    rw [neg_nonneg, ← abs_eq_zero.trans sub_eq_zero]
    exact ⟨fun h => le_antisymm h (abs_nonneg _), fun h => h.le⟩
  simp [sub_nonneg, h]

def chargeBoundsArgs (cap : ℝ) (mc : ModeCharges) (i : ℤ × ℤ) (p : ℝ × ℝ) (ε : ℝ) :=
  scalarArgs [cap,mc.curl i p,mc.product i p,mc.gradient i p,mc.length i p,ε]

private theorem chargeBounds_eval (cap : ℝ) (mc : ModeCharges) (i : ℤ × ℤ) (p : ℝ × ℝ) (ε : ℝ) :
    chargeBounds.eval (chargeBoundsArgs cap mc i p ε) =
      scalarArgs (([cap-|mc.curl i p|,cap-|mc.product i p|,cap-|mc.gradient i p|,
        cap-mc.gradient i p*mc.length i p,cap-mc.gradient i p/(mc.length i p)] : List ℝ).map (ε + ·)) := by
  change scalarArgs [
    ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [], (ε+cap-Real.sqrt ((mc.curl i p)^2)),
    ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [], (ε+cap-Real.sqrt ((mc.product i p)^2)),
    ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [], (ε+cap-Real.sqrt ((mc.gradient i p)^2)),
    ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [], (ε+cap-mc.gradient i p*mc.length i p),
    ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [], (ε+cap-mc.gradient i p/(mc.length i p))] = _
  congr 1
  simp [Coord, Real.sqrt_sq_eq_abs, ← add_sub_assoc]

theorem chargeBounds_iff (cap : ℝ) (mc : ModeCharges) (i : ℤ × ℤ) (p : ℝ × ℝ) :
    (∀ ε : ℝ, 0 < ε → allPositive [[],[],[],[],[]]
      (chargeBounds.eval (chargeBoundsArgs cap mc i p ε))) ↔
      |mc.curl i p| ≤ cap ∧ |mc.product i p| ≤ cap ∧ |mc.gradient i p| ≤ cap ∧
        mc.gradient i p*mc.length i p ≤ cap ∧ mc.gradient i p*(mc.length i p)⁻¹ ≤ cap := by
  simp only [chargeBounds_eval]
  refine (weak_strict_args [cap-|mc.curl i p|,cap-|mc.product i p|,cap-|mc.gradient i p|,
    cap-mc.gradient i p*mc.length i p,cap-mc.gradient i p/(mc.length i p)] []).trans ?_
  simp [sub_nonneg, div_eq_mul_inv]

def chargeSignsAndBoundsArgs (cap : ℝ) (ec : EntryCharges) (p : ℝ × ℝ) (ε : ℝ) :=
  scalarArgs [cap,ec.curlCharge p,ec.gradCharge p,ec.velCharge p,ec.stretchConst,ε]

private theorem chargeSignsAndBounds_eval (cap : ℝ) (ec : EntryCharges) (p : ℝ × ℝ) (ε : ℝ) :
    chargeSignsAndBounds.eval (chargeSignsAndBoundsArgs cap ec p ε) =
      scalarArgs (([ec.curlCharge p,ec.gradCharge p,ec.velCharge p,cap-|ec.curlCharge p|,
        cap-|ec.gradCharge p|,cap-|ec.velCharge p|,cap-|ec.stretchConst|] : List ℝ).map (ε + ·)) := by
  change scalarArgs [
    ∑ _ : Coord [], ∑ _ : Coord [], (ε+ec.curlCharge p),
    ∑ _ : Coord [], ∑ _ : Coord [], (ε+ec.gradCharge p),
    ∑ _ : Coord [], ∑ _ : Coord [], (ε+ec.velCharge p),
    ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [], (ε+cap-Real.sqrt ((ec.curlCharge p)^2)),
    ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [], (ε+cap-Real.sqrt ((ec.gradCharge p)^2)),
    ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [], (ε+cap-Real.sqrt ((ec.velCharge p)^2)),
    ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [], (ε+cap-Real.sqrt (ec.stretchConst^2))] = _
  congr 1
  simp [Coord, Real.sqrt_sq_eq_abs, ← add_sub_assoc]

theorem chargeSignsAndBounds_iff (cap : ℝ) (ec : EntryCharges) (p : ℝ × ℝ) :
    (∀ ε : ℝ, 0 < ε → allPositive [[],[],[],[],[],[],[]]
      (chargeSignsAndBounds.eval (chargeSignsAndBoundsArgs cap ec p ε))) ↔
      (0 ≤ ec.curlCharge p ∧ 0 ≤ ec.gradCharge p ∧ 0 ≤ ec.velCharge p) ∧
        |ec.curlCharge p| ≤ cap ∧ |ec.gradCharge p| ≤ cap ∧ |ec.velCharge p| ≤ cap ∧
          |ec.stretchConst| ≤ cap := by
  simp only [chargeSignsAndBounds_eval]
  refine (weak_strict_args [ec.curlCharge p,ec.gradCharge p,ec.velCharge p,cap-|ec.curlCharge p|,
    cap-|ec.gradCharge p|,cap-|ec.velCharge p|,cap-|ec.stretchConst|] []).trans ?_
  simp [sub_nonneg, and_assoc]

theorem checked_positive {shapes : List Shape} (domain : Region P Q)
    (values : TensorMap (P :: Q) input)
    (kernel : TensorMap input (shapes.map fun s => ⟨.real,s⟩))
    (w : (checked domain values kernel).witness) (q : Tuple Tensor Q)
    (h : domain.Mem w.val q) :
    allPositive shapes (kernel.eval (values.eval (.cons w.val q))) := by
  simpa only [checked, Region.Mem, TensorMap.pipeMaps_eval] using w.property q h

theorem Replay.positive {A : Type} {shapes : List Shape}
    {kernel : TensorMap input (shapes.map fun s => ⟨.real,s⟩)} {w : Tensor P}
    {args : A → Tuple Tensor input}
    (r : Replay w kernel args) (a : A) :
    allPositive shapes (kernel.eval (args a)) := by
  have h := checked_positive r.domain r.values kernel ⟨w, r.checks⟩ (r.encode a) (r.admits a)
  simpa only [r.eval_eq a] using h

theorem nonneg_of_replay (w : Tensor W) (x : ℝ)
    (r : Replay w (shapes := [[]]) nonneg (fun ε : {ε : ℝ // 0 < ε} => scalarArgs [x,(ε : ℝ)])) : 0 ≤ x :=
  (nonnegative_iff_positive_slack x).2 fun ε hε => by
    have hp := r.positive ⟨ε,hε⟩
    change (∀ _ : Coord [], 0 < ∑ _ : Coord [], ∑ _ : Coord [], (ε+x)) ∧ True at hp
    simpa [Coord, add_comm] using hp.1 (fun i => Fin.elim0 i)

end
end AlpogeBuckmaster.Translation.ModeCover
