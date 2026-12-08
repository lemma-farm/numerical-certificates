import Certificate.CertificateScalars
import Translation.CellConstants

namespace AlpogeBuckmaster.Translation.CertificateScalars

open NumericalCertificates
open RowActuators (Layout)
open ShapeCandidate (Data Tests)
open private weightArgs_eval from Translation.CellConstants
noncomputable section

attribute [local irreducible] Region.Mem CellConstants.weightArgs

/-- The projection forgets the extra tests and retains the packed candidate. -/
def cellWitness (s : Layout n) (w : (certificate s).witness) :
    (CellConstants.certificate s).witness :=
  ⟨w.val, fun xs hp => ((Region.inter_mem _ _ _ _).mp (w.property xs hp)).1⟩

def shiftTable (s : Layout n) (w : Tensor (Data s)) :=
  RowActuators.shiftTable s (ShapeCandidate.baseData s w)

def value (s : Layout n) (w : Tensor (Data s)) (f : ScalarField) : ℝ :=
  ShiftEnclosure.packedEntry (shiftTable s w) 0 f.column

private def twistWitness (s : Layout n) (w : (certificate s).witness) :
    twistCertificate.witness := by
  refine ⟨ShiftEnclosure.scalarData s.rowShift.shift (shiftTable s w.val), ?_⟩
  intro xs hp
  cases xs with | cons ε xs =>
  cases xs
  let tests : Tuple Tensor (Tests s) := .cons ε (.cons (fun _ => 0) (.cons (fun _ => 0)
    (.cons (fun _ => 0) (.cons (fun _ => 0) (.cons (fun _ => 0) (.cons (fun _ => 0) (.cons (fun _ => 0) .nil)))))))
  have premise : (certificate s).premise.Mem w.val tests := by
    unfold Region.Mem at hp ⊢
    exact hp
  have h := w.property tests premise
  simp only [certificate, Region.inter_mem] at h
  have test := h.2.1
  unfold Region.Mem twistCheck at test
  unfold Region.Mem
  dsimp only [tests] at test
  rw [TensorMap.pipeMaps_eval, weightArgs_eval] at test
  exact test

theorem twist_value (s : Layout n) (w : (certificate s).witness) :
    value s w.val .twist = 1 ∨ value s w.val .twist = 2 := by
  let v := value s w.val .twist
  have slacks : 0 ≤ -|(v - 1) * (v - 2)| := by
    apply (nonnegative_iff_positive_slack _).2
    intro ε he
    let a := twistWitness s w
    have h := scalar_check a twistResidual (by simp) ε he
    let env : Tuple Tensor [ScalarWitness, R0] := .cons a.val (.cons (fun _ => ε) .nil)
    let x := (readField (.here : Slot [ScalarWitness, R0] _) .twist).eval env
    have hx (u : Coord []) : x u = v := (readField_eval _ _ _ _).trans
      (ShiftEnclosure.scalarData_value s.rowShift.shift (shiftTable s w.val) .twist)
    change 0 < ∑ u : Coord [], ∑ _ : Coord [],
      (ε - Real.sqrt (((x u - 1) * (x u - 2)) ^ 2)) at h
    rw [add_comm, ← sub_eq_add_neg]
    simpa [Coord, hx, Real.sqrt_sq_eq_abs] using h
  have eq : (v - 1) * (v - 2) = 0 := abs_eq_zero.mp (le_antisymm (neg_nonneg.mp slacks) (abs_nonneg _))
  exact (mul_eq_zero.mp eq).imp sub_eq_zero.mp sub_eq_zero.mp

/-- The case distinction decodes the checked discrete column as a natural. -/
def decodeTwist (r : ℝ) : ℕ := if r = 1 then 1 else 2

theorem decodeTwist_cast {r : ℝ} (h : r = 1 ∨ r = 2) : (decodeTwist r : ℝ) = r := by
  rcases h with rfl | rfl <;> norm_num [decodeTwist]

theorem decodeTwist_cases (r : ℝ) : decodeTwist r = 1 ∨ decodeTwist r = 2 := by
  unfold decodeTwist
  split <;> simp

end
end AlpogeBuckmaster.Translation.CertificateScalars
