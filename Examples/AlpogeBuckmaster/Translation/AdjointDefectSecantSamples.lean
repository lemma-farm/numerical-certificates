import Certificate.AdjointDefectSecantSamples
import Translation.AdjointDefectSecant
import Translation.AdjointDefectLipschitz

namespace AlpogeBuckmaster.Translation.AdjointDefectEnclosure
open NumericalCertificates RealNode Breakdown
open ShiftEnclosure (vectorTensor)
noncomputable section

set_option maxHeartbeats 800000

def secantQuery (v : Tensor P) (σ : ℝ) (y : Space) (h : ℝ) : Tuple Tensor (SecantQuery P) :=
  .cons v (.cons (fun _ => σ) (.cons (vectorTensor y) (.cons (fun _ => h) .nil)))

private def gate (i j : Fin n) : ℝ := ((if (i.val : ℤ)-j.val=0 then 1 else 0 : ℤ) : ℝ)
private theorem gate_eq (i j : Fin n) : gate i j = if i=j then 1 else 0 := by
  simp [gate,sub_eq_zero,Fin.ext_iff.symm, apply_ite]

theorem moveAxis_eval (b : Fin 3) (v : Tensor P) (σ : ℝ) (y : Space) (h : ℝ) :
    (moveAxis b P).eval (secantQuery v σ y h) = fieldPoint v σ (y+h • unitVector b) := by
  let endpoint (i : Coord [3]) :=
    ∑ a : Coord [3], ∑ _ : Coord [], (y (a 0)+gate (i 0) b*h)*gate (i 0) (a 0)
  change Tuple.cons (F := Tensor) v (.cons (a := R0) (fun _ => σ) (.cons (a := Vec 3) endpoint .nil)) = _
  have value (i : Coord [3]) : endpoint i = vectorTensor (y+h • unitVector b) i := by
    unfold endpoint
    simp_rw [sumVector]
    change (∑ a : Fin 3, ∑ _ : Coord [], (y a+gate (i 0) b*h)*gate (i 0) a) = _
    simp [Coord, gate_eq, mul_ite, ite_mul, PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,
      vectorTensor,unitVector,PiLp.single_apply,eq_comm]
  rw [funext value]
  rfl

theorem secantColumns_eval (base x y z : Space) (h : ℝ) (i j : Fin 3) :
    (secantColumns.eval (.cons (vectorTensor base) (.cons (vectorTensor x) (.cons (vectorTensor y)
      (.cons (vectorTensor z) (.cons (fun _ => h) .nil)))))).get .here (pairCoord i j) =
      (gate j 0*(x i-base i)+gate j 1*(y i-base i)+gate j 2*(z i-base i))/h := by
  change (∑ u : Coord [3], ∑ a : Coord [3], ∑ b : Coord [3], ∑ c : Coord [3], ∑ _ : Coord [],
    ((gate j 0*(x (a 0)-base (u 0))+gate j 1*(y (b 0)-base (u 0))+
      gate j 2*(z (c 0)-base (u 0)))/h)*gate i (u 0)*gate i (a 0)*gate i (b 0)*gate i (c 0)) = _
  simp_rw [sumVector]
  change (∑ u : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ _ : Coord [],
    ((gate j 0*(x a-base u)+gate j 1*(y b-base u)+gate j 2*(z c-base u))/h)*
     gate i u*gate i a*gate i b*gate i c) = _
  simp [Coord,gate_eq,mul_ite]

/-- The actual field's Cartesian secants come from the packed values at the
original point and the three displaced points. -/
theorem fieldSecants_eval (field : TensorMap [P,R0,Vec 3] [Vec 3]) (v : Tensor P)
    (σ : ℝ) (F : Space → Space) (y : Space) (h : ℝ)
    (point : ∀ x, field.eval (fieldPoint v σ x) = .cons (vectorTensor (F x)) .nil)
    (i j : Fin 3) :
    ((fieldSecants field).eval (secantQuery v σ y h)).get .here (pairCoord i j) = secant F y h j i := by
  let f₀ := field.eval (fieldPoint v σ y)
  let f₁ := field.eval (fieldPoint v σ (y+h • unitVector 0))
  let f₂ := field.eval (fieldPoint v σ (y+h • unitVector 1))
  let f₃ := field.eval (fieldPoint v σ (y+h • unitVector 2))
  simp only [fieldSecants, TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval, moveAxis_eval]
  change (secantColumns.eval (((f₀.append f₁).append (f₂.append f₃)).append
    (.cons (a := R0) (fun _ => h) .nil))).get .here (pairCoord i j) = _
  have h₀ : f₀ = .cons (vectorTensor (F y)) .nil := point y
  have h₁ : f₁ = .cons (vectorTensor (F (y+h • unitVector 0))) .nil := point _
  have h₂ : f₂ = .cons (vectorTensor (F (y+h • unitVector 1))) .nil := point _
  have h₃ : f₃ = .cons (vectorTensor (F (y+h • unitVector 2))) .nil := point _
  rw [h₀, h₁, h₂, h₃]
  simp only [Tuple.append]
  rw [secantColumns_eval]
  fin_cases j <;>
    norm_num [gate, secant, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]

private theorem tuple_one (xs : Tuple Tensor [Q]) : xs = .cons (xs.get .here) .nil := by
  cases xs with | cons _ tail =>
  cases tail
  rfl

theorem fieldSecants_tuple_eval (field : TensorMap [P,R0,Vec 3] [Vec 3]) (v : Tensor P)
    (σ : ℝ) (F : Space → Space) (y : Space) (h : ℝ)
    (point : ∀ x, field.eval (fieldPoint v σ x) = .cons (vectorTensor (F x)) .nil) :
    (fieldSecants field).eval (secantQuery v σ y h) = .cons (fun u => secant F y h (u 1) (u 0)) .nil := by
  rw [tuple_one ((fieldSecants field).eval _)]
  congr 1
  funext u
  have eta : pairCoord (u 0) (u 1) = u := by
    funext j
    fin_cases j <;> rfl
  exact (congrArg (((fieldSecants field).eval (secantQuery v σ y h)).get .here) eta.symm).trans
    (fieldSecants_eval field v σ F y h point (u 0) (u 1))

def marginArgs (v : Tensor P) (σ : ℝ) (y : Space) (h cap ε : ℝ) : Tuple Tensor (MarginQuery P) :=
  .cons v (.cons (fun _ => σ) (.cons (vectorTensor y) (.cons (fun _ => h)
    (.cons (fun _ => cap) (.cons (fun _ => ε) .nil)))))

theorem pointSecantMargin_eval (field : TensorMap [P,R0,Vec 3] [Vec 3])
    (predicted : TensorMap [P,R0,Vec 3] [Mat 3 3]) (v : Tensor P)
    (σ : ℝ) (F : Space → Space) (G : Space →L[ℝ] Space) (y : Space) (h cap ε : ℝ)
    (point : ∀ x, field.eval (fieldPoint v σ x) = .cons (vectorTensor (F x)) .nil)
    (atPin : predicted.eval (fieldPoint v σ y) = .cons (matrixTensor G) .nil) :
    (pointSecantMargin field predicted).eval (marginArgs v σ y h cap ε) =
      secantMargin.eval (secantArgs G F y h cap ε) := by
  simp only [pointSecantMargin, TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval]
  change secantMargin.eval ((predicted.eval (fieldPoint v σ y)).append
    (((fieldSecants field).eval (secantQuery v σ y h)).append
      (.cons (a := R0) (fun _ => cap) (.cons (a := R0) (fun _ => ε) .nil)))) = _
  rw [atPin, fieldSecants_tuple_eval field v σ F y h point]
  rfl

end
end AlpogeBuckmaster.Translation.AdjointDefectEnclosure
