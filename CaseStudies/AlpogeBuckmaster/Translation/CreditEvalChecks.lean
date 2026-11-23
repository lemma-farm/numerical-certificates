import Certificate.RealNode
import NumericalCertificates.Auxiliary
import PaperDefinitions

namespace AlpogeBuckmaster.Translation.CreditEval
open NumericalCertificates RealNode Breakdown.CertCell
noncomputable section

private abbrev IntegerScalar : TensorTy := ⟨.int, []⟩

private def scalarCoord : Coord [] := fun i => Fin.elim0 i

def integerEquality : TensorMap [IntegerScalar,IntegerScalar] [R0] :=
  tensorMap [x,y] =>
    letTensor agreement : R0 := ∑ᵀ over [x,y] => δ[x,y];
    yieldTensors [agreement]

def IntegerEqual (x y : ℤ) : Prop :=
  0 < (integerEquality.eval (.cons (fun _ => x) (.cons (fun _ => y) .nil))).get .here scalarCoord

theorem integerEqual_iff (x y : ℤ) : IntegerEqual x y ↔ x = y := by
  change 0 < (∑ _ : Coord [], ∑ _ : Coord [], ((if x-y = 0 then 1 else 0 : ℤ) : ℝ)) ↔ _
  by_cases h : x = y <;> simp [h, sub_eq_zero]

def weakOrder : TensorMap [R0,R0,R0] [R0] :=
  tensorMap [x,y,ε] =>
    letTensor gap : R0 := ∑ᵀ over [x,y,ε] => y - x + ε;
    yieldTensors [gap]

def WeakOrder (x y : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    0 < (weakOrder.eval (.cons (fun _ => x) (.cons (fun _ => y) (.cons (fun _ => ε) .nil)))).get .here scalarCoord

theorem weakOrder_iff (x y : ℝ) : WeakOrder x y ↔ x ≤ y := by
  change (∀ ε : ℝ, 0 < ε → 0 < y - x + ε + 0 + 0 + 0) ↔ _
  simp only [add_zero, ← nonnegative_iff_positive_slack, sub_nonneg]

def RealEqual (x y : ℝ) : Prop := WeakOrder x y ∧ WeakOrder y x

theorem realEqual_iff (x y : ℝ) : RealEqual x y ↔ x = y := by
  simp [RealEqual, weakOrder_iff, le_antisymm_iff]

def HarmonicChecks (azimuth : ℕ) (lattice harmonic : ℤ × ℤ) : Prop :=
  IntegerEqual (labelTime lattice) harmonic.1 ∧ IntegerEqual (labelAzimuth azimuth lattice) harmonic.2

theorem harmonicChecks_iff (azimuth : ℕ) (lattice harmonic : ℤ × ℤ) :
    HarmonicChecks azimuth lattice harmonic ↔ labelHarmonic azimuth lattice = harmonic := by
  simp only [HarmonicChecks, integerEqual_iff, labelHarmonic]
  exact ⟨fun h => Prod.ext h.1 h.2, fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩⟩

end
end AlpogeBuckmaster.Translation.CreditEval
