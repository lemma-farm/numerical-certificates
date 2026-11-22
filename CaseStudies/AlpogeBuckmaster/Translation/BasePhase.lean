import Auxiliary.ProfilePhase
import Auxiliary.ShiftMesh
import Claims
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace AlpogeBuckmaster.Translation.ProfileField
open NumericalCertificates RealNode Breakdown.CertCell.GivenShape
open Set Filter
open scoped Topology
noncomputable section

def logPhase (A B s : ℝ) := A * Real.log (1+s/B)

theorem logPhase_hasDerivAt {A B s : ℝ} (hB : 0 < B) (hs : -B < s) :
    HasDerivAt (logPhase A B) (A/(B+s)) s := by
  have hp : 0 < 1+s/B := by
    rw [show 1+s/B=(B+s)/B by field_simp]
    exact div_pos (by linarith) hB
  have hd := (((hasDerivAt_id s).div_const B).const_add 1).log hp.ne'
  convert hd.const_mul A using 1
  · rfl
  · simp only [id_eq]
    field_simp [hB.ne',hp.ne',show B+s ≠ 0 by linarith]

theorem logPhase_scaledSlope (A : ℝ) {B s : ℝ} (hB : 0 < B) (hs : 0 ≤ s) :
    2*A*s/(B+s) = 2*s*deriv (logPhase A B) s := by
  rw [(logPhase_hasDerivAt hB (by linarith : -B < s)).deriv]
  ring

private theorem higher {A B s : ℝ} (hB : 0 < B) (hs : -B < s) :
    iteratedDeriv 2 (logPhase A B) s = -A/(B+s)^2 ∧
    iteratedDeriv 3 (logPhase A B) s = 2*A/(B+s)^3 := by
  have second (x : ℝ) (hx : -B < x) : iteratedDeriv 2 (logPhase A B) x = -A/(B+x)^2 := by
    have eq : deriv (logPhase A B) =ᶠ[𝓝 x] (fun t => A/(B+t)) := by
      filter_upwards [lt_mem_nhds hx] with t ht using (logPhase_hasDerivAt hB ht).deriv
    rw [show 2 = 1+1 by rfl,iteratedDeriv_succ,iteratedDeriv_one,eq.deriv_eq]
    have hd := (hasDerivAt_const x A).div ((hasDerivAt_id x).const_add B) (by dsimp; linarith)
    have hd' := hd.deriv
    change deriv (fun t => A/(B+t)) x = (0*(B+x)-A*1)/(B+x)^2 at hd'
    simpa using hd'
  refine ⟨second s hs,?_⟩
  have eq : iteratedDeriv 2 (logPhase A B) =ᶠ[𝓝 s] (fun t => -A/(B+t)^2) := by
    filter_upwards [lt_mem_nhds hs] with t ht using second t ht
  rw [show 3 = 2+1 by rfl,iteratedDeriv_succ,eq.deriv_eq]
  have h : B+s ≠ 0 := by linarith
  have hd := (hasDerivAt_const s (-A)).div (((hasDerivAt_id s).const_add B).pow 2) (pow_ne_zero _ h)
  have value := hd.deriv
  change deriv (fun t => -A/(B+t)^2) s = (0*(B+s)^2 - (-A)*(2*(B+s)^1*1))/((B+s)^2)^2 at value
  rw [value]
  field_simp
  ring

/-- The logarithmic ansatz meets both clauses of the authors' radial-phase
predicate. Twice the absolute amplitude bounds all three scaled derivatives. -/
theorem logPhase_isRadialPhase (A B : ℝ) (hB : 0 < B) : IsRadialPhase (logPhase A B) := by
  constructor
  · refine ⟨B,hB,contDiffOn_const.mul (ContDiffOn.log ?_ ?_)⟩
    · fun_prop
    · intro x hx
      change -B < x at hx
      intro h
      field_simp [hB.ne'] at h
      linarith
  · refine ⟨2*|A|,?_⟩
    intro s hs
    have pos : 0 < B+s := by linarith
    have dom : -B < s := by linarith
    rw [(logPhase_hasDerivAt hB dom).deriv,(higher (A:=A) hB dom).1,(higher (A:=A) hB dom).2]
    simp only [abs_mul,abs_div,abs_neg,abs_pow,abs_of_nonneg hs,abs_of_pos pos,show |(2:ℝ)| = 2 by norm_num]
    have bd (k : ℕ) : s^k*|A|/(B+s)^k ≤ |A| := by
      apply (div_le_iff₀ (pow_pos pos k)).2
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs (by linarith) k) (abs_nonneg A)
    have one := bd 1
    simp only [pow_one] at one
    rw [← mul_div_assoc,← mul_div_assoc,← mul_div_assoc]
    refine ⟨by linarith [abs_nonneg A],by linarith [bd 2,abs_nonneg A],?_⟩
    calc
      _ = 2*(s^3*|A|/(B+s)^3) := by ring
      _ ≤ _ := by linarith [bd 3]

private abbrev phaseOffset (c : Chart) := (StepPhase.Data c.stepCells c.stepDegree).shape.head!

def decodedBasePhase (c : Chart) (rs : List Member) (w : Tensor (Data c rs)) :=
  logPhase (ShiftEnclosure.packedEntry w 0 (phaseOffset c))
    (ShiftEnclosure.packedEntry w 0 (phaseOffset c+1))

attribute [local irreducible] Region.Mem in
theorem denominator_pos (c : Chart) (rs : List Member) (w : (certificate c rs).witness) :
    0 < ShiftEnclosure.packedEntry w.val 0 (phaseOffset c+1) := by
  let xs : Tuple Tensor [R0] := .cons (fun _ => 1) .nil
  have hp : (certificate c rs).premise.Mem w.val xs := by
    unfold Region.Mem; exact ⟨fun _ => zero_lt_one,trivial⟩
  have pass := w.property xs hp
  simp only [certificate,Region.inter_mem] at pass
  let o : Coord [] := fun i => Fin.elim0 i
  have head := pass.1
  unfold Region.Mem at head
  have h := head.2.1 o
  let env : Tuple Tensor [Data c rs] := .cons w.val .nil
  change 0 < ∑ u : Coord [_], (((if ((u 0).val : ℤ) - ((phaseOffset c : ℤ)+1)=0 then 1 else 0 : ℤ) : ℝ) * w.val u) at h
  rw [← Nat.cast_add_one] at h
  change 0 < (ShiftEnclosure.readAt (.here : Slot [Data c rs] _) (phaseOffset c+1)).eval env o at h
  exact h.trans_eq (ShiftEnclosure.readAt_eval (.here : Slot [Data c rs] _) (phaseOffset c+1) env o)

theorem decodedBasePhase_valid (c : Chart) (rs : List Member) (w : (certificate c rs).witness) :
    IsRadialPhase (decodedBasePhase c rs w.val) :=
  logPhase_isRadialPhase _ _ (denominator_pos c rs w)

end
end AlpogeBuckmaster.Translation.ProfileField

namespace AlpogeBuckmaster.Translation.ProfileKey
open NumericalCertificates RealNode ShiftEnclosure
noncomputable section

set_option maxHeartbeats 1400000 in
/-- The first two key outputs read the same packed amplitude and denominator
at every query, including queries on the rotation axis. -/
theorem basePhase_outputs (l : Layout) (key : Key) (w : Tensor (Data l))
    (t x : Tensor R0) (y : Tensor (Vec 3)) (r : Tensor R0) (s : ℝ)
    (q : Tensor (Vec l.parameters)) (σ : Tensor R0) (o : Coord []) :
    let offset := (StepPhase.Data l.stepCells l.stepDegree).shape.head!
    let A := packedEntry w 0 offset
    let B := packedEntry w 0 (offset+1)
    let env : Tuple Tensor (Prepared l) := .cons w (.cons t (.cons x (.cons y (.cons r
      (.cons (fun _ => s) (.cons q (.cons σ .nil)))))))
    let out := (basePhase l key).eval env
    out.get .here o = ProfileField.logPhase A B s ∧
      out.get (.next .here) o = 2*A*s/(B+s) := by
  intro offset A B env out
  let data : Tuple Tensor [Data l] := .cons w .nil
  let value (i : ℕ) := (readAt (.here : Slot [Data l] _) i).eval data
  have read (i : ℕ) (u : Coord []) : value i u = packedEntry w 0 i := readAt_eval _ _ data u
  constructor
  · change (∑ a : Coord [], ∑ b : Coord [], ∑ _ : Coord [],
      value offset a * Real.log (1+s/value (offset+1) b)) = _
    simp only [read]
    simp [Coord,ProfileField.logPhase,A,B]
  · change (∑ a : Coord [], ∑ b : Coord [], ∑ _ : Coord [],
      2*value offset a*s/(value (offset+1) b+s)) = _
    simp only [read]
    simp [Coord,A,B]

/-- The coefficient of the moving phase is the authors' parameter pairing.
The entries after the two logarithmic parameters are the rate vector. -/
theorem basePhase_rate (l : Layout) (key : Key) (w : Tensor (Data l))
    (t x : Tensor R0) (y : Tensor (Vec 3)) (r sq : Tensor R0)
    (q : Tensor (Vec l.parameters)) (σ : Tensor R0) (o : Coord []) :
    let offset := (StepPhase.Data l.stepCells l.stepDegree).shape.head! + 2
    let env : Tuple Tensor (Prepared l) := .cons w (.cons t (.cons x (.cons y (.cons r
      (.cons sq (.cons q (.cons σ .nil)))))))
    ((basePhase l key).eval env).get (.next (.next .here)) o =
      Breakdown.CellReduction.Instantiation.phaseRate
        (fun i => packedEntry w offset i.val) (fun i => q (vecCoord i)) := by
  intro offset env
  let data : Tuple Tensor [Data l] := .cons w .nil
  let v : Tensor (Vec l.parameters) := (ShiftEnclosure.slice (.here : Slot [Data l] _) offset).eval data
  have width : offset + l.parameters ≤ (Data l).shape.head! := by
    change offset + l.parameters ≤ offset + l.parameters + _ + _
    omega
  have hv (i : Fin l.parameters) : v (vecCoord i) = packedEntry w offset i.val :=
    slice_packedEntry (.here : Slot [Data l] _) data offset width i
  let gate (a b : Fin l.parameters) : ℝ := ((if (a.val : ℤ)-b.val=0 then 1 else 0 : ℤ) : ℝ)
  have sel (a b : Fin l.parameters) : gate a b = if a=b then 1 else 0 := by
    by_cases e : a=b <;> simp [gate,sub_eq_zero,e,Fin.ext_iff.symm]
  change (∑ a : Coord [l.parameters], ∑ b : Coord [l.parameters], v a*q b*gate (a 0) (b 0)) = _
  simp_rw [sumVector]
  change (∑ a : Fin l.parameters, ∑ b : Fin l.parameters, v (vecCoord a)*q (vecCoord b)*gate a b) = _
  simp only [sel,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true,hv]
  rfl

end
end AlpogeBuckmaster.Translation.ProfileKey
