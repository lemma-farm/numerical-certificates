import Certificate.FourierReferenceSecant
import Auxiliary.FourierReferenceSecantLimit
import Auxiliary.ComplexCoordinates
import Translation.CellLeafBoundsForms
import Translation.WeightEnclosureAdmissible
import Translation.ChartBoundEvaluation

namespace AlpogeBuckmaster.Translation.FourierReference

open NumericalCertificates RealNode ComplexNode ComplexNode.CoordinateEvaluation WeightEnclosure
open Breakdown Breakdown.CertCell Breakdown.CoerciveWeak
open Breakdown.CellCert.GivenFields (ChartParams)
open InstantiationCandidate (Layout)
open private velocityQuery incrementMatrix flattenIncrement curlIncrement scaledAllowance from Certificate.FourierReferenceSecant
open private curl_eval from Translation.CellLeafBoundsForms
open private referenceInput_eval from Translation.ReferenceInstantiationData
open private fieldWitness given_eq from Translation.FourierReferenceCandidate
open TensorMap (pipeMaps_eval pairMaps_eval)
noncomputable section

set_option maxHeartbeats 1000000

abbrev velocityInputs (data : Tensor P) (σ : ℝ) (y : Space) : Tuple Tensor [P,R0,Vec 3] :=
  .cons data (.cons (fun _ => σ) (.cons (ShiftEnclosure.vectorTensor y) .nil))

abbrev incrementInputs (data : Tensor P) (σ : ℝ) (y : Space) (h : ℝ) : Tuple Tensor [P,R0,Vec 3,R0] :=
  (velocityInputs data σ y).append (.cons (fun _ => h) .nil)

private theorem velocityQuery_eval (j : Fin 3) (data : Tensor P) (σ : ℝ) (y : Space) (h : ℝ) :
    (velocityQuery j).eval (incrementInputs data σ y h) = velocityInputs data σ (y+h • unitVector j) := by
  have eq (u : Coord [3]) : (∑ v : Coord [3], ∑ _ : Coord [],
      (y (v 0)+(gate (u 0) j : ℝ)*h) * (gate (u 0) (v 0) : ℝ)) = (y+h • unitVector j) (u 0) := by
    simp only [sum_scalar]
    calc
      _ = y (u 0)+(gate (u 0) j : ℝ)*h := sum_gate_vec (fun v => y (v 0)+(gate (u 0) j : ℝ)*h) (u 0)
      _ = _ := by simp [gate_cast, unitVector, PiLp.add_apply, PiLp.smul_apply, mul_ite, ite_mul, eq_comm]
  let pack (z : Tensor (Vec 3)) : Tuple Tensor [P,R0,Vec 3] :=
    .cons data (.cons (fun _ => σ) (.cons z .nil))
  exact congrArg pack (funext eq)

private theorem incrementMatrix_eval (u a b c : Fin 3 → ℂ) :
    incrementMatrix.eval (.cons (fun x => u (x 0)) (.cons (fun x => a (x 0))
      (.cons (fun x => b (x 0)) (.cons (fun x => c (x 0)) .nil)))) =
      .cons (fun x => ![a,b,c] (x 1) (x 0) - u (x 0)) .nil := by
  have eq (i j : Fin 3) : (∑ u₀ : Coord [3], ∑ u₁ : Coord [3], ∑ u₂ : Coord [3], ∑ u₃ : Coord [3],
    ((gate j 0 : ℂ)*a (axis u₁)+(gate j 1 : ℂ)*b (axis u₂)+(gate j 2 : ℂ)*c (axis u₃)-u (axis u₀)) *
      (gate i (axis u₀) : ℂ) * (gate i (axis u₁) : ℂ) * (gate i (axis u₂) : ℂ) * (gate i (axis u₃) : ℂ)) =
      ![a,b,c] j i - u i := by
    simp only [sum_gate_vec]
    fin_cases j <;> norm_num [gate_cast, axis, vecCoord]
  exact congrArg (fun v : Tensor (CMat 3 3) => Tuple.cons v .nil) (funext fun x => eq (x 0) (x 1))

attribute [local irreducible] incrementMatrix velocityQuery

theorem velocityIncrements_eval (v : TensorMap [P,R0,Vec 3] [CVec 3]) (data : Tensor P) (σ : ℝ)
    (y : Space) (h : ℝ) (f : Space → Fin 3 → ℂ)
    (sample : ∀ z, v.eval (velocityInputs data σ z) = .cons (fun u => f z (u 0)) .nil) :
    (velocityIncrements v).eval (incrementInputs data σ y h) =
      .cons (fun u => increment f y h (u 0,u 1)) .nil := by
  let x := incrementInputs data σ y h
  have s (j : Fin 3) : ((velocityQuery j).pipeMaps v).eval x =
      .cons (fun u => f (y+h • unitVector j) (u 0)) .nil := by
    rw [pipeMaps_eval, velocityQuery_eval, sample]
  have b : v.eval (velocityInputs data σ y) = .cons (fun u => f y (u 0)) .nil := sample y
  simp only [velocityIncrements, pipeMaps_eval, pairMaps_eval]
  change incrementMatrix.eval (((v.eval (velocityInputs data σ y)).append
    (v.eval ((velocityQuery 0).eval x))).append ((v.eval ((velocityQuery 1).eval x)).append
      (v.eval ((velocityQuery 2).eval x)))) = _
  have sr (j : Fin 3) : v.eval ((velocityQuery j).eval x) =
      .cons (fun u => f (y+h • unitVector j) (u 0)) .nil := by
    rw [← pipeMaps_eval]
    exact s j
  rw [b, sr 0, sr 1, sr 2]
  erw [incrementMatrix_eval]
  apply congrArg (fun v : Tensor (CMat 3 3) => Tuple.cons v .nil)
  funext u
  generalize u 1 = j
  fin_cases j <;> rfl

private def flatIndex (i j : Fin 3) : Fin 9 :=
  ⟨3*i.val+j.val, by have hi := i.isLt; have hj := j.isLt; omega⟩

private theorem flattenIncrement_eval (g : Fin 3 × Fin 3 → ℂ) :
    flattenIncrement.eval (.cons (fun x => g (x 0,x 1)) .nil) =
      .cons (fun u => flattenGrad g (u 0)) .nil := by
  unfold flattenIncrement
  apply congrArg (fun v : Tensor (CVec 9) => Tuple.cons v .nil)
  funext o
  change (∑ u : Coord [3,3], (gate (o 0) (flatIndex (u 0) (u 1)) : ℂ)*g (u 0,u 1)) = _
  rw [sumMatrix]
  have entry (k : Fin 9) : (∑ i : Fin 3, ∑ j : Fin 3, (gate k (flatIndex i j) : ℂ)*g (i,j)) =
      flattenGrad g k := by
    let e : Fin 3 × Fin 3 ≃ Fin 9 := finProdFinEquiv
    have index (i j : Fin 3) : flatIndex i j = e (i,j) := Fin.ext (Nat.add_comm _ _)
    calc
      _ = ∑ v : Fin 3 × Fin 3, (gate k (e v) : ℂ) * g v := by
        simp [Fintype.sum_prod_type, index]
      _ = ∑ v : Fin 9, (gate k v : ℂ) * g (e.symm v) := by
        simpa using e.sum_comp (fun v => (gate k v : ℂ) * g (e.symm v))
      _ = _ := by simp [gate_cast, ite_mul, flattenGrad, e]
  exact entry (o 0)

private theorem curlIncrement_eval (g : Fin 3 × Fin 3 → ℂ) :
    curlIncrement.eval (.cons (fun x => g (x 0,x 1)) .nil) =
      .cons (fun u => curlOfGrad g (u 0)) .nil := by
  let x : Tuple Tensor [CMat 3 3] := .cons (fun u => g (u 0,u 1)) .nil
  have h := curl_eval (.here : Slot [CMat 3 3] _) x (fun i j => g (i,j)) rfl
  change Tuple.cons ((CellLeafBounds.curl (.here : Slot [CMat 3 3] _)).eval x) .nil = _
  rw [h]
  congr 1
  funext o
  have hs (i j l : Fin 3) : Breakdown.CellCert.permSign i j l = alternatingSymbol i j l := by
    fin_cases i <;> fin_cases j <;> fin_cases l <;> norm_num [Breakdown.CellCert.permSign, alternatingSymbol]
  simp [Breakdown.CellCert.CellAnalysis.curlComp, curlOfGrad, hs, CellLeafBounds.vector]

theorem gradientIncrementMap_eval (v : TensorMap [P,R0,Vec 3] [CVec 3]) (data : Tensor P) (σ : ℝ)
    (y : Space) (h : ℝ) (f : Space → Fin 3 → ℂ)
    (sample : ∀ z, v.eval (velocityInputs data σ z) = .cons (fun u => f z (u 0)) .nil) :
    (gradientIncrementMap v).eval (incrementInputs data σ y h) =
      .cons (fun u => flattenGrad (increment f y h) (u 0)) .nil := by
  rw [gradientIncrementMap, pipeMaps_eval, velocityIncrements_eval v data σ y h f sample, flattenIncrement_eval]

theorem curlIncrementMap_eval (v : TensorMap [P,R0,Vec 3] [CVec 3]) (data : Tensor P) (σ : ℝ)
    (y : Space) (h : ℝ) (f : Space → Fin 3 → ℂ)
    (sample : ∀ z, v.eval (velocityInputs data σ z) = .cons (fun u => f z (u 0)) .nil) :
    (curlIncrementMap v).eval (incrementInputs data σ y h) =
      .cons (fun u => curlOfGrad (increment f y h) (u 0)) .nil := by
  rw [curlIncrementMap, pipeMaps_eval, velocityIncrements_eval v data σ y h f sample, curlIncrement_eval]

def secantArguments (u : Fin n → ℂ) (b h curvature ε : ℝ) : Tuple Tensor [CVec n,R0,R0,R0,R0] :=
  .cons (fun k => u (k 0)) (.cons (fun _ => b) (.cons (fun _ => h)
    (.cons (fun _ => curvature) (.cons (fun _ => ε) .nil))))

theorem secantAmplitudeCheck_mem (source : TensorMap (P :: T) [CVec n,R0,R0,R0,R0])
    (data : Tensor P) (xs : Tuple Tensor T) (u : Fin n → ℂ) (b h curvature ε : ℝ)
    (value : source.eval (.cons data xs) = secantArguments u b h curvature ε) :
    (secantAmplitudeCheck n source).Mem data xs ↔ 0 < h*(b+h*curvature)-Real.sqrt (cnormSq u)+ε := by
  apply amplitudeCheck_mem _ _ data xs u (h*(b+h*curvature)) ε
  rw [pipeMaps_eval, value]
  change Tuple.cons (F := Tensor) (a := CVec n) (fun k => u (k 0))
    (.cons (a := R0) (fun _ => ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [], h*(b+h*curvature))
      (.cons (a := R0) (fun _ => ε) .nil)) = _
  simp [amplitudeArguments]

attribute [local irreducible] chartBoundInput

theorem chartSecantInputs_eval (length : Fin width) (b : ChartBoundLayout width)
    (source : TensorMap Γ [CVec width,CVec n,Vec 3,R0,R0,R0]) (env : Tuple Tensor Γ)
    (w : Tensor (CVec width)) (u : Fin n → ℂ) (y : Space) (h curvature ε : ℝ) (A : ChartParams)
    (value : source.eval env = .cons w (.cons (fun k => u (k 0)) (.cons (WeightEnclosure.vector y)
      (.cons (fun _ => h) (.cons (fun _ => curvature) (.cons (fun _ => ε) .nil))))))
    (hL : A.L0 = readReal w length) :
    (chartSecantInputs length b source).eval env =
      secantArguments u ((decodeChartBound b w).eval A y) h curvature ε := by
  simp only [chartSecantInputs, pipeMaps_eval, pairMaps_eval, value]
  let tail : Tuple Tensor [R0,R0,R0] := .cons (fun _ => h) (.cons (fun _ => curvature) (.cons (fun _ => ε) .nil))
  change Tuple.cons (F := Tensor) (a := CVec n) (fun k => u (k 0))
    (((chartBoundInput length b).eval (.cons w (.cons (WeightEnclosure.vector y) .nil))).append tail) = _
  erw [chartBoundInput_eval length b w y A hL]
  rfl

end
end AlpogeBuckmaster.Translation.FourierReference
