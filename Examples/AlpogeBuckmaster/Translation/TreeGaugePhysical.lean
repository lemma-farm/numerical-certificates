import Certificate.TreeGaugePhysical
import Translation.TreeGaugeChecks
import Translation.TreeCandidateProgramTools
import Auxiliary.ComplexCoordinates
import Translation.AppendBlock

namespace AlpogeBuckmaster.Translation.TreeGaugePhysical
open NumericalCertificates RealNode TreeCandidate TreeCandidate.Program
open ComplexNode.CoordinateEvaluation (delta gate_cast)
open TreeGauge (PressureFace primitive)
open private one from Translation.AppendBlock
open TensorMap (pipeMaps_eval pairMaps_eval)
noncomputable section

variable {P : TensorTy} {rows terms classes : ℕ}

abbrev Owners (rows classes : ℕ) : TensorTy := ⟨Kind.int,[rows,classes]⟩

private theorem top_eval (radial : Tensor (Flags rows)) (h₁ l₁ h₂ l₂ : Tensor (Vec rows))
    (r : Fin rows) :
    ((combineEnds rows).eval (.cons radial (.cons h₁ (.cons l₁ (.cons h₂ (.cons l₂ .nil)))))).get .here (vecCoord r) =
      if radial (vecCoord r) = 0 then h₂ (vecCoord r) else h₁ (vecCoord r) - l₁ (vecCoord r) := by
  let entry (a : ℤ) (b c d : ℝ) := (delta a : ℝ)*d + (1 - (delta a : ℝ))*(b-c)
  change (∑ a : Coord [rows], ∑ b : Coord [rows], ∑ c : Coord [rows], ∑ d : Coord [rows],
      entry (radial a) (h₁ b) (l₁ c) (h₂ d) * (ComplexNode.CoordinateEvaluation.gate r (a 0) : ℝ) * (ComplexNode.CoordinateEvaluation.gate r (b 0) : ℝ) *
        (ComplexNode.CoordinateEvaluation.gate r (c 0) : ℝ) * (ComplexNode.CoordinateEvaluation.gate r (d 0) : ℝ)) = _
  simp_rw [sumVector]
  change (∑ a : Fin rows, ∑ b : Fin rows, ∑ c : Fin rows, ∑ d : Fin rows,
      entry (radial (vecCoord a)) (h₁ (vecCoord b)) (l₁ (vecCoord c)) (h₂ (vecCoord d)) *
        (ComplexNode.CoordinateEvaluation.gate r a : ℝ) * (ComplexNode.CoordinateEvaluation.gate r b : ℝ) * (ComplexNode.CoordinateEvaluation.gate r c : ℝ) * (ComplexNode.CoordinateEvaluation.gate r d : ℝ)) = _
  by_cases h : radial (vecCoord r) = 0 <;> simp [gate_cast, mul_ite, entry, delta, h]

private theorem bottom_eval (radial : Tensor (Flags rows)) (h₁ l₁ h₂ l₂ : Tensor (Vec rows))
    (r : Fin rows) :
    ((combineEnds rows).eval (.cons radial (.cons h₁ (.cons l₁ (.cons h₂ (.cons l₂ .nil)))))).get (.next .here)
      (vecCoord r) = (if radial (vecCoord r) = 0 then l₂ (vecCoord r) else 0) := by
  change (∑ a : Coord [rows], ∑ b : Coord [rows],
    (delta (radial a) : ℝ) * l₂ b * (ComplexNode.CoordinateEvaluation.gate r (a 0) : ℝ) * (ComplexNode.CoordinateEvaluation.gate r (b 0) : ℝ)) = _
  simp_rw [sumVector]
  change (∑ a : Fin rows, ∑ b : Fin rows, (delta (radial (vecCoord a)) : ℝ) *
    l₂ (vecCoord b) * (ComplexNode.CoordinateEvaluation.gate r a : ℝ) * (ComplexNode.CoordinateEvaluation.gate r b : ℝ)) = _
  by_cases h : radial (vecCoord r) = 0 <;> simp [gate_cast, mul_ite, delta, h]

theorem directions_eval (top bottom : Tensor (Vec rows)) (hi lo : Tensor (Owners rows classes))
    (r : Fin rows) (c : Fin classes) :
    ((directions rows classes).eval (.cons top (.cons bottom (.cons hi (.cons lo .nil))))).get .here (pairCoord r c) =
      (hi (pairCoord r c) : ℝ) * top (vecCoord r) - (lo (pairCoord r c) : ℝ) * bottom (vecCoord r) := by
  change (∑ a : Coord [rows], ∑ b : Coord [rows], ∑ h : Coord [rows,classes], ∑ l : Coord [rows,classes],
    ((hi h : ℝ)*top a - (lo l : ℝ)*bottom b) * (ComplexNode.CoordinateEvaluation.gate r (a 0) : ℝ) * (ComplexNode.CoordinateEvaluation.gate r (b 0) : ℝ) *
      (ComplexNode.CoordinateEvaluation.gate r (h 0) : ℝ) * (ComplexNode.CoordinateEvaluation.gate c (h 1) : ℝ) * (ComplexNode.CoordinateEvaluation.gate r (l 0) : ℝ) * (ComplexNode.CoordinateEvaluation.gate c (l 1) : ℝ)) = _
  simp_rw [sumVector, sumMatrix]
  change (∑ a : Fin rows, ∑ b : Fin rows, ∑ i : Fin rows, ∑ j : Fin classes,
    ∑ t : Fin rows, ∑ u : Fin classes,
    ((hi (pairCoord i j) : ℝ)*top (vecCoord a) - (lo (pairCoord t u) : ℝ)*bottom (vecCoord b)) *
      (ComplexNode.CoordinateEvaluation.gate r a : ℝ) * (ComplexNode.CoordinateEvaluation.gate r b : ℝ) * (ComplexNode.CoordinateEvaluation.gate r i : ℝ) * (ComplexNode.CoordinateEvaluation.gate c j : ℝ) *
        (ComplexNode.CoordinateEvaluation.gate r t : ℝ) * (ComplexNode.CoordinateEvaluation.gate c u : ℝ)) = _
  simp [gate_cast, mul_ite]

private theorem unit_eval (top bottom : Tensor (Vec rows)) (r : Fin rows) :
    ((unitMoment rows).eval (.cons top (.cons bottom .nil))).get .here (vecCoord r) =
      top (vecCoord r) - bottom (vecCoord r) := by
  change (∑ a : Coord [rows], ∑ b : Coord [rows],
    (top a-bottom b) * (ComplexNode.CoordinateEvaluation.gate r (a 0) : ℝ) * (ComplexNode.CoordinateEvaluation.gate r (b 0) : ℝ)) = _
  simp_rw [sumVector]
  change (∑ a : Fin rows, ∑ b : Fin rows,
    (top (vecCoord a)-bottom (vecCoord b)) * (ComplexNode.CoordinateEvaluation.gate r a : ℝ) * (ComplexNode.CoordinateEvaluation.gate r b : ℝ)) = _
  simp [gate_cast, mul_ite]

private def endpointArgs (c : Tensor (Mat rows terms)) (lo hi : Tensor (Vec rows)) (rad : Tensor (Flags rows)) :
    Tuple Tensor (PressureArgs rows terms) := .cons c (.cons lo (.cons hi (.cons rad .nil)))

private def primitiveValue (c : Tensor (Mat rows terms)) (b : Tensor (Vec rows)) (e : ℕ) :
    Tensor (Vec rows) :=
  ((primitive rows terms e).eval (.cons c (.cons b .nil))).get .here

private theorem endMoments_unfold (c : Tensor (Mat rows terms)) (l h : Tensor (Vec rows))
    (a : Tensor (Flags rows)) :
    (endMoments rows terms).eval (endpointArgs c l h a) =
      (combineEnds rows).eval (.cons a (.cons (primitiveValue c h 1) (.cons (primitiveValue c l 1)
        (.cons (primitiveValue c h 2) (.cons (primitiveValue c l 2) .nil))))) := by
  simp only [endMoments, pipeMaps_eval, pairMaps_eval]
  change (combineEnds rows).eval ((Tuple.cons (a := Flags rows) a .nil).append
    (((primitive rows terms 1).eval (.cons c (.cons h .nil))).append
      (((primitive rows terms 1).eval (.cons c (.cons l .nil))).append
        (((primitive rows terms 2).eval (.cons c (.cons h .nil))).append
          ((primitive rows terms 2).eval (.cons c (.cons l .nil))))))) = _
  rw [one ((primitive rows terms 1).eval (.cons c (.cons h .nil))),
    one ((primitive rows terms 1).eval (.cons c (.cons l .nil))),
    one ((primitive rows terms 2).eval (.cons c (.cons h .nil))),
    one ((primitive rows terms 2).eval (.cons c (.cons l .nil)))]
  rfl

structure PressureInputs (P : TensorTy) (rows terms : ℕ) where
  coefficients : Values P (Mat rows terms)
  low : Values P (Vec rows)
  high : Values P (Vec rows)
  radial : Values P (Flags rows)

def PressureInputs.ends (p : PressureInputs P rows terms) : TensorMap [P] [Vec rows,Vec rows] :=
  (collect (.cons p.coefficients (.cons p.low (.cons p.high (.cons p.radial .nil))))).pipeMaps
    (endMoments rows terms)

def PressureInputs.top (p : PressureInputs P rows terms) : Values P (Vec rows) :=
  p.ends.pipeMaps (.ret (.cons .here .nil))

def PressureInputs.unit (p : PressureInputs P rows terms) : Values P (Vec rows) :=
  p.ends.pipeMaps (unitMoment rows)

def PressureInputs.direction (p : PressureInputs P rows terms)
    (hi lo : Values P (Owners rows classes)) : Values P (Mat rows classes) :=
  (p.ends.pairMaps (hi.pairMaps lo)).pipeMaps (directions rows classes)

/-- The basis row is truncated at the selected pressure degree. Extra
columns are zero, so the declared table width may be shared by all keys. -/
structure PressureInputs.Matches (p : PressureInputs P rows terms) (w : Tensor P)
    (face : Fin rows → PressureFace) : Prop where
  degree : ∀ r, (face r).degree+1 ≤ terms
  coefficients : ∀ r j, Program.read p.coefficients w (pairCoord r j) =
    if j.val < (face r).degree+1 then (face r).testCoef (face r).degree j.val else 0
  low : ∀ r, Program.read p.low w (vecCoord r) = (face r).low
  high : ∀ r, Program.read p.high w (vecCoord r) = (face r).high
  radial : ∀ r, Program.read p.radial w (vecCoord r) = if (face r).radial then 1 else 0

private theorem primitiveValue_eq (p : PressureInputs P rows terms) (w : Tensor P)
    (face : Fin rows → PressureFace) (h : p.Matches w face) (r : Fin rows)
    (b : Tensor (Vec rows)) (e : ℕ) :
    primitiveValue (Program.read p.coefficients w) b e (vecCoord r) = (face r).anti e (b (vecCoord r)) := by
  rw [primitiveValue, TreeGauge.primitive_eval]
  let term (j : ℕ) := (face r).testCoef (face r).degree j * (b (vecCoord r))^(j+e) / ((j+e : ℕ) : ℝ)
  calc
    _ = ∑ j : Fin terms, if j.val < (face r).degree+1 then term j.val else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      rw [h.coefficients]
      by_cases hj : j.val < (face r).degree+1 <;> simp [hj, term]
    _ = ∑ j ∈ Finset.range terms, if j < (face r).degree+1 then term j else 0 :=
      Fin.sum_univ_eq_sum_range (fun j => if j < (face r).degree+1 then term j else 0) _
    _ = _ := by
      rw [← Finset.sum_filter]
      have range_eq : (Finset.range terms).filter (· < (face r).degree+1) =
          Finset.range ((face r).degree+1) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨And.right, fun hj => ⟨lt_of_lt_of_le hj (h.degree r),hj⟩⟩
      rw [range_eq]
      rfl

private theorem ends_eval (p : PressureInputs P rows terms) (w : Tensor P) :
    p.ends.eval (.cons w .nil) =
      (endMoments rows terms).eval (endpointArgs (Program.read p.coefficients w)
        (Program.read p.low w) (Program.read p.high w) (Program.read p.radial w)) := by
  simp only [PressureInputs.ends, pipeMaps_eval, collect_cons_eval]
  rfl

theorem PressureInputs.endpoints (p : PressureInputs P rows terms) (w : Tensor P)
    (face : Fin rows → PressureFace) (h : p.Matches w face) (r : Fin rows) :
    (p.ends.eval (.cons w .nil)).get .here (vecCoord r) = (face r).top ∧
    (p.ends.eval (.cons w .nil)).get (.next .here) (vecCoord r) = (face r).bottom := by
  rw [ends_eval, endMoments_unfold]
  constructor
  · rw [top_eval, primitiveValue_eq p w face h, primitiveValue_eq p w face h,
      primitiveValue_eq p w face h, h.low, h.high, h.radial]
    cases e : (face r).radial <;> simp [PressureFace.top, e]
  · rw [bottom_eval, primitiveValue_eq p w face h, h.low, h.radial]
    cases e : (face r).radial <;> simp [PressureFace.bottom, e]

theorem PressureInputs.top_at (p : PressureInputs P rows terms) (w : Tensor P)
    (face : Fin rows → PressureFace) (h : p.Matches w face) (r : Fin rows) :
    Program.read p.top w (vecCoord r) = (face r).top := by
  unfold Program.read PressureInputs.top
  rw [pipeMaps_eval]
  exact (p.endpoints w face h r).1

private theorem ends_tuple (p : PressureInputs P rows terms) (w : Tensor P) :
    p.ends.eval (.cons w .nil) = .cons ((p.ends.eval (.cons w .nil)).get .here)
      (.cons ((p.ends.eval (.cons w .nil)).get (.next .here)) .nil) := by
  cases p.ends.eval (.cons w .nil) with
  | cons a t => cases t with | cons b t => cases t; rfl

theorem PressureInputs.unit_at (p : PressureInputs P rows terms) (w : Tensor P)
    (face : Fin rows → PressureFace) (h : p.Matches w face) (r : Fin rows) :
    Program.read p.unit w (vecCoord r) = (face r).top - (face r).bottom := by
  unfold Program.read PressureInputs.unit
  rw [pipeMaps_eval]
  conv_lhs => rw [ends_tuple p w]
  rw [unit_eval, (p.endpoints w face h r).1, (p.endpoints w face h r).2]

theorem PressureInputs.direction_at (p : PressureInputs P rows terms) (w : Tensor P)
    (face : Fin rows → PressureFace) (h : p.Matches w face)
    (hi lo : Values P (Owners rows classes)) (r : Fin rows) (c : Fin classes) :
    Program.read (p.direction hi lo) w (pairCoord r c) =
      (Program.read hi w (pairCoord r c) : ℝ) * (face r).top -
        (Program.read lo w (pairCoord r c) : ℝ) * (face r).bottom := by
  unfold Program.read PressureInputs.direction
  rw [pipeMaps_eval, pairMaps_eval, pairMaps_eval, readTuple hi w, readTuple lo w, ends_tuple p w]
  simp only [Tuple.append, Tuple.get]
  rw [directions_eval, (p.endpoints w face h r).1, (p.endpoints w face h r).2]

end
end AlpogeBuckmaster.Translation.TreeGaugePhysical
