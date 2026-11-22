import Auxiliary.ProfileField
import NumericalCertificates.Auxiliary

namespace AlpogeBuckmaster.Translation.ProfileField
open NumericalCertificates RealNode
noncomputable section

def stepData (c : Chart) (rs : List Member) (w : Tensor (Data c rs)) :
    Tensor (StepPhase.Data c.stepCells c.stepDegree) :=
  (stepPrefix c (.here : Slot [Data c rs] _)).eval (.cons w .nil)

private def gate (a b : ℤ) : ℝ := ((if a-b=0 then 1 else 0 : ℤ) : ℝ)

private theorem gate_fin (a b : Fin k) : gate a.val b.val = if a=b then 1 else 0 := by
  by_cases e : a=b <;> simp [gate,sub_eq_zero,e,Fin.ext_iff.symm]

private theorem pick (j : Fin m) (f : Fin m → ℝ) : (∑ a, f a * gate j.val a.val) = f j := by
  simp [gate_fin,mul_ite]

/-- Reading a phase coordinate from a field reads that very slot of its header. -/
theorem stepData_entry (c : Chart) (rs : List Member) (w : Tensor (Data c rs))
    (i : Fin ((StepPhase.Data c.stepCells c.stepDegree).shape.head!)) (j : Fin ((Data c rs).shape.head!))
    (h : i.val = j.val) : stepData c rs w (vecCoord i) = w (vecCoord j) := by
  change (∑ u : Coord [_], w u * gate i.val (u 0).val) = _
  rw [sumVector]
  change (∑ a : Fin ((Data c rs).shape.head!), w (vecCoord a) * gate i.val a.val) = _
  rw [h]
  exact pick j (fun a => w (vecCoord a))

/-- All centre and tangent extractions preserve the family header entrywise,
independently of the offset of their individual payloads. -/
theorem extract_header (c : Chart) (f : FieldSpec) (offset : ℕ) (w : Slot Γ (Vec n)) (env : Tuple Tensor Γ)
    (i : Fin ((Data (f.chart c) f.members).shape.head!)) (j : Fin n)
    (hi : i.val < header c) (hj : i.val = j.val) :
    (extract c f offset w).eval env (vecCoord i) = env.get w (vecCoord j) := by
  have before_header (extra : ℕ) :
      (if ((i.val : ℤ)+(header c+extra : ℕ)-(header c : ℤ))/(header c+extra : ℕ)=0 then (1 : ℤ) else 0) = 1 := by
    have hlt : (i.val : ℤ) < (header c : ℤ) := by exact_mod_cast hi
    rw [ite_eq_left (Int.ediv_eq_zero_of_lt (by push_cast; omega) (by push_cast; omega))]
  change (∑ u : Coord [n], gate (u 0).val ((i.val : ℤ) +
    (1-(if ((i.val : ℤ)+(header c+_ : ℕ)-(header c : ℤ))/(header c+_ : ℕ)=0 then 1 else 0))*((offset : ℤ)-header c)) *
    env.get w u) = _
  rw [before_header]
  simp only [sub_self,zero_mul,add_zero]
  rw [sumVector,hj]
  change (∑ a : Fin n, gate a.val j.val * env.get w (vecCoord a)) = _
  simp [gate_fin,ite_mul]

attribute [local irreducible] Region.Mem

/-- The radial-phase witness comes from the common header, including for a
field with an empty mode list. -/
def stepWitness (c : Chart) (rs : List Member) (w : (certificate c rs).witness) :
    (StepPhase.certificate c.stepCells c.stepDegree).witness := by
  refine ⟨stepData c rs w.val,?_⟩
  intro xs
  cases xs with | cons ε xs =>
  cases xs
  intro hp
  have pre : (certificate c rs).premise.Mem w.val (.cons ε .nil) := by
    unfold Region.Mem at hp ⊢
    exact hp
  have h := w.property _ pre
  simp only [certificate,Region.inter_mem] at h
  have phase := h.2.1
  unfold Region.Mem at phase ⊢
  change allPositive _ ((TensorMap.pipeMaps (stepArgs c rs) _).eval _) at phase
  rw [TensorMap.pipeMaps_eval] at phase
  exact phase

def centreData (c : Chart) (f : FieldSpec) (fs : List FieldSpec) (w : Tensor (FamilyData c f fs)) :
    Tensor (Data (f.chart c) f.members) :=
  (extract c f (header c) (.here : Slot [FamilyData c f fs] _)).eval (.cons w .nil)

/-- The first field check in the family reads the centre block with the
family's shared step data, rates and base phase. -/
def centreWitness (c : Chart) (f : FieldSpec) (fs : List FieldSpec) (arity : fs.length = c.parameters)
    (w : (affineCertificate c f fs arity).witness) : (certificate (f.chart c) f.members).witness := by
  refine ⟨centreData c f fs w.val,?_⟩
  intro xs
  cases xs with | cons ε xs =>
  cases xs
  intro hp
  have pre : (affineCertificate c f fs arity).premise.Mem w.val (.cons ε .nil) := by
    unfold Region.Mem at hp ⊢
    exact hp
  have h := w.property _ pre
  simp only [affineCertificate,familyChecks,Region.inter_mem] at h
  have centre := h.1
  unfold Region.Mem at centre ⊢
  change allPositive _ ((TensorMap.pipeMaps _ _).eval _) at centre
  rw [TensorMap.pipeMaps_eval] at centre
  exact centre

end
end AlpogeBuckmaster.Translation.ProfileField
