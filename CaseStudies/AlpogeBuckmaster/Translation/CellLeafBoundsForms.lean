import Certificate.CellLeafBounds
import Auxiliary.ShiftMesh
import Claims

namespace AlpogeBuckmaster.Translation.CellLeafBounds
open NumericalCertificates RealNode ComplexNode Breakdown Breakdown.CellCert Breakdown.CellCert.CellAnalysis
noncomputable section

abbrev scalar (x : ℝ) : Tensor R0 := fun _ => x
abbrev vector (x : Fin n → ℂ) : Tensor (CVec n) := fun i => x (i 0)
abbrev mat (x : Fin m → Fin n → ℂ) : Tensor (CMat m n) := fun i => x (i 0) (i 1)
abbrev triple (x y z : ℝ) : Tensor (Vec 3) := fun i => ![x,y,z] (i 0)
abbrev charges (c p g l : ℝ) : Tensor (Vec 4) := fun i => ![c,p,g,l] (i 0)

private def gate (i j : ℤ) : ℝ := ((if i-j=0 then 1 else 0 : ℤ) : ℝ)
private theorem gate_fin (i j : Fin n) : gate i.val j.val = if i=j then 1 else 0 := by
  by_cases hij : i=j
  · simp [gate, hij]
  · have h : i.val ≠ j.val := fun h => hij (Fin.ext h)
    simp [gate, sub_eq_zero, h, hij]

private theorem gate_complex (i j : Fin n) : ((gate i.val j.val : ℝ) : ℂ) = if i=j then 1 else 0 := by
  rw [gate_fin]
  by_cases h : i=j <;> simp [h]

private theorem sqMod (z : ℂ) : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
  simpa [Complex.normSq_apply, pow_two] using (Complex.sq_norm z).symm

private theorem vector_coord {n : ℕ} (u : Coord [n]) : vecCoord (u 0) = u := by
  funext i
  exact Fin.cases rfl (fun j => Fin.elim0 j) i

private theorem gradientSlots_eval (s : Slot Γ (CMat 3 3)) (t : Tuple Tensor Γ)
    (S : Fin 3 → Fin 3 → ℂ) (hs : t.get s = mat S) (i : Fin 12) :
    (gradientSlots s).eval t (vecCoord i) =
      if h : i.val < 9 then S ⟨i.val / 3, by omega⟩ ⟨i.val % 3, Nat.mod_lt _ (by decide)⟩ else 0 := by
  change (∑ u : Coord [3,3], ((gate i.val (3*(u 0).val+(u 1).val) : ℝ) : ℂ) * t.get s u) = _
  rw [hs, sumMatrix]
  change (∑ a : Fin 3, ∑ b : Fin 3, ((gate i.val (3*a.val+b.val) : ℝ) : ℂ) * S a b) = _
  fin_cases i <;> norm_num [gate, Fin.sum_univ_succ]

private theorem velocitySlots_eval (v : Slot Γ (CVec 3)) (t : Tuple Tensor Γ)
    (V : Fin 3 → ℂ) (hv : t.get v = vector V) (i : Fin 12) :
    (velocitySlots v).eval t (vecCoord i) =
      if h : i.val < 9 then 0 else V ⟨i.val - 9, by omega⟩ := by
  change (∑ u : Coord [3], ((gate i.val (9+(u 0).val) : ℝ) : ℂ) * t.get v u) = _
  rw [hv, sumVector]
  change (∑ a : Fin 3, ((gate i.val (9+a.val) : ℝ) : ℂ) * V a) = _
  fin_cases i <;> norm_num [gate, Fin.sum_univ_succ]

theorem pairField_eval (S : Fin 3 → Fin 3 → ℂ) (V : Fin 3 → ℂ) :
    pairField.eval (.cons (mat S) (.cons (vector V) .nil)) = .cons (vector (pairVec S V)) .nil := by
  let t : Tuple Tensor [CMat 3 3,CVec 3] := .cons (mat S) (.cons (vector V) .nil)
  let s := (gradientSlots (.here : Slot [CMat 3 3,CVec 3] _)).eval t
  let v := (velocitySlots (.next (.next .here) : Slot [CVec 12,CMat 3 3,CVec 3] _)).eval (.cons s t)
  have hp (i : Fin 12) : (∑ u : Coord [12], ∑ w : Coord [12],
      (s u+v w)*((gate i.val (u 0).val : ℝ) : ℂ)*((gate i.val (w 0).val : ℝ) : ℂ)) =
        pairVec S V i := by
    simp_rw [sumVector]
    change (∑ u : Fin 12, ∑ w : Fin 12, (s (vecCoord u)+v (vecCoord w))*
      ((gate i.val u.val : ℝ) : ℂ)*((gate i.val w.val : ℝ) : ℂ)) = _
    simp only [gate_complex, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    have hs := gradientSlots_eval (.here : Slot [CMat 3 3,CVec 3] _) t S rfl i
    have hv := velocitySlots_eval (.next (.next .here) : Slot [CVec 12,CMat 3 3,CVec 3] _) (.cons s t) V rfl i
    change s (vecCoord i) = _ at hs
    change v (vecCoord i) = _ at hv
    rw [hs, hv]
    by_cases h : i.val < 9 <;> simp [pairVec, h]
  change Tuple.cons (F := Tensor) (a := CVec 12) (fun u : Coord [12] =>
    ∑ a : Coord [12], ∑ b : Coord [12],
      (s a+v b)*((gate (u 0).val (a 0).val : ℝ) : ℂ)*((gate (u 0).val (b 0).val : ℝ) : ℂ)) .nil = _
  congr 1
  funext u
  exact hp (u 0)

private theorem curl_sign (i a b : Fin 3) :
    gate a.val ((i.val+2 : ℤ)%3) * gate b.val ((i.val+1 : ℤ)%3) -
      gate a.val ((i.val+1 : ℤ)%3) * gate b.val ((i.val+2 : ℤ)%3) =
        Breakdown.CellCert.permSign i b a := by
  fin_cases i <;> fin_cases a <;> fin_cases b <;> norm_num [gate, Breakdown.CellCert.permSign]

private theorem curl_eval (s : Slot Γ (CMat 3 3)) (t : Tuple Tensor Γ)
    (S : Fin 3 → Fin 3 → ℂ) (hs : t.get s = mat S) :
    (curl s).eval t = vector (curlComp S) := by
  funext u
  rw [← vector_coord u]
  let i := u 0
  change (∑ w : Coord [3,3],
    ((gate (w 0).val ((i.val+2 : ℤ)%3) * gate (w 1).val ((i.val+1 : ℤ)%3) -
      gate (w 0).val ((i.val+1 : ℤ)%3) * gate (w 1).val ((i.val+2 : ℤ)%3) : ℝ) : ℂ) *
        t.get s w) = curlComp S i
  rw [hs, sumMatrix]
  change (∑ a : Fin 3, ∑ b : Fin 3,
    ((gate a.val ((i.val+2 : ℤ)%3) * gate b.val ((i.val+1 : ℤ)%3) -
      gate a.val ((i.val+1 : ℤ)%3) * gate b.val ((i.val+2 : ℤ)%3) : ℝ) : ℂ) * S a b) = _
  simp only [curl_sign, curlComp]
  rw [Finset.sum_comm]

private theorem vectorSq_eval (v : Slot Γ (CVec 3)) (t : Tuple Tensor Γ)
    (V : Fin 3 → ℂ) (hv : t.get v = vector V) (o : Coord []) :
    (vectorSq v).eval t o = vecSq V := by
  change (∑ u : Coord [3], ((t.get v u).re^2 + (t.get v u).im^2)) = _
  simp_rw [hv, sqMod, sumVector]
  rfl

private theorem gradientSq_eval (s : Slot Γ (CMat 3 3)) (t : Tuple Tensor Γ)
    (S : Fin 3 → Fin 3 → ℂ) (hs : t.get s = mat S) (o : Coord []) :
    (gradientSq s).eval t o = sumSq S := by
  change (∑ u : Coord [3,3], ((t.get s u).re^2 + (t.get s u).im^2)) = _
  simp_rw [hs, sqMod, sumMatrix]
  rfl

theorem metric_eval (S : Fin 3 → Fin 3 → ℂ) (V : Fin 3 → ℂ) :
    metric.eval (.cons (mat S) (.cons (vector V) .nil)) =
      .cons (scalar (curlSq S)) (.cons (scalar (sumSq S)) (.cons (scalar (vecSq V)) .nil)) := by
  let t : Tuple Tensor [CMat 3 3,CVec 3] := .cons (mat S) (.cons (vector V) .nil)
  let c := (curl (.here : Slot [CMat 3 3,CVec 3] _)).eval t
  let cc := (vectorSq (.here : Slot [CVec 3,CMat 3 3,CVec 3] _)).eval (.cons c t)
  let ss := (gradientSq (.next (.next .here) : Slot [R0,CVec 3,CMat 3 3,CVec 3] _)).eval (.cons cc (.cons c t))
  let vv := (vectorSq (.next (.next (.next (.next .here))) : Slot [R0,R0,CVec 3,CMat 3 3,CVec 3] _)).eval
    (.cons ss (.cons cc (.cons c t)))
  have hc : c = vector (curlComp S) := curl_eval _ t S rfl
  have hcc : cc = scalar (curlSq S) := funext (vectorSq_eval _ (.cons c t) _ hc)
  have hss : ss = scalar (sumSq S) :=
    funext (gradientSq_eval (.next (.next .here)) (.cons cc (.cons c t)) S rfl)
  have hvv : vv = scalar (vecSq V) :=
    funext (vectorSq_eval (.next (.next (.next (.next .here)))) (.cons ss (.cons cc (.cons c t))) V rfl)
  change Tuple.cons cc (.cons ss (.cons vv .nil)) = _
  rw [hcc, hss, hvv]

private theorem conj_eq (z : ℂ) : (⟨z.re, -z.im⟩ : ℂ) = (starRingEnd ℂ) z := rfl

theorem sesq_eval (A : Slot Γ (CMat 12 12)) (u : Slot Γ (CVec 12)) (t : Tuple Tensor Γ)
    (M : Matrix (Fin 12) (Fin 12) ℂ) (U : Fin 12 → ℂ)
    (hA : t.get A = mat M) (hu : t.get u = vector U) (o : Coord []) :
    (sesq A u).eval t o = sesqValue M U := by
  change (∑ a : Coord [12,12], ∑ x : Coord [12], ∑ y : Coord [12],
    (((⟨(t.get u x).re, -(t.get u x).im⟩ : ℂ) * t.get A a * t.get u y).re) *
      gate (a 0).val (x 0).val * gate (a 1).val (y 0).val) = _
  simp_rw [conj_eq, hA, hu, sumMatrix, sumVector]
  change (∑ i : Fin 12, ∑ j : Fin 12, ∑ x : Fin 12, ∑ y : Fin 12,
    ((starRingEnd ℂ) (U x) * M i j * U y).re * gate i.val x.val * gate j.val y.val) = _
  simp only [gate_fin, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp only [sesqValue, Complex.re_sum]

theorem charge_eval (d : Slot Γ (Vec 3)) (c g v : Slot Γ R0) (t : Tuple Tensor Γ)
    (a b e x y z : ℝ) (hd : t.get d = triple a b e)
    (hc : t.get c = scalar x) (hg : t.get g = scalar y) (hv : t.get v = scalar z) (o : Coord []) :
    (charge d c g v).eval t o = a*x+b*y+e*z := by
  change (∑ u : Coord [3], ∑ p : Coord [], ∑ q : Coord [], ∑ r : Coord [],
    t.get d u*(gate (u 0).val 0 * t.get c p + gate (u 0).val 1 * t.get g q +
      gate (u 0).val 2 * t.get v r)) = _
  simp_rw [hd, hc, hg, hv, sumVector]
  norm_num [Coord, Fin.sum_univ_succ, gate, triple, vecCoord, scalar]; ring

theorem loss_eval (c g v lam p d l : Slot Γ R0) (t : Tuple Tensor Γ)
    (C G V A P D L : ℝ)
    (hc : t.get c = scalar C) (hg : t.get g = scalar G) (hv : t.get v = scalar V)
    (ha : t.get lam = scalar A) (hp : t.get p = scalar P) (hd : t.get d = scalar D)
    (hl : t.get l = scalar L) (o : Coord []) :
    (loss c g v lam p d l).eval t o =
      A*C + Exterior.traceFreeConst*P*Real.sqrt G*Real.sqrt V +
        (1/2)*Exterior.traceFreeConst*D*(L*G+V/L) := by
  change (∑ i : Coord [], ∑ j : Coord [], ∑ k : Coord [], ∑ a : Coord [], ∑ b : Coord [],
    ∑ e : Coord [], ∑ f : Coord [],
    (t.get lam a * t.get c i +
      Real.sqrt (((7:ℤ):ℝ)/((2:ℤ):ℝ)) * t.get p b * Real.sqrt (t.get g j) * Real.sqrt (t.get v k) +
        (((1:ℤ):ℝ)/((2:ℤ):ℝ)) * Real.sqrt (((7:ℤ):ℝ)/((2:ℤ):ℝ)) * t.get d e *
          (t.get l f * t.get g j + t.get v k / t.get l f))) = _
  simp [hc,hg,hv,ha,hp,hd,hl,Coord,Exterior.traceFreeConst,scalar]

end
end AlpogeBuckmaster.Translation.CellLeafBounds
