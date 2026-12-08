import Auxiliary.ShiftSamples

namespace AlpogeBuckmaster.Translation.ShiftEnclosure
open NumericalCertificates RealNode
noncomputable section

private def query (s : Layout) (w : Tensor (Data s)) (q : Tensor (Vec s.chart.parameters))
    (σ : ℝ) (y : Space3) : Tuple Tensor [Data s,Vec s.chart.parameters,R0,Vec 3] :=
  .cons w (.cons q (.cons (fun _ => σ) (.cons (vectorTensor y) .nil)))

private def familyTensor (s : Layout) (w : Tensor (Data s)) (q : Tensor (Vec s.chart.parameters))
    (σ : ℝ) (y : Space3) := ((familyField s).eval (query s w q σ y)).get .here

private def referenceTensor (s : Layout) (w : Tensor (Data s)) (σ : ℝ) (y : Space3) :=
  ((referenceField s).eval (query s w (fun _ => 0) σ y)).get .here

def familyAt (s : Layout) (w : Tensor (Data s)) (q : Fin s.chart.parameters → ℝ) (σ : ℝ) (y : Space3) : Space3 :=
  WithLp.toLp 2 (fun i => familyTensor s w (fun u => q (u 0)) σ y (vecCoord i))

def referenceAt (s : Layout) (w : Tensor (Data s)) (σ : ℝ) (y : Space3) : Space3 :=
  WithLp.toLp 2 (fun i => referenceTensor s w σ y (vecCoord i))

private theorem singleton_repr (v : Tuple Tensor [Vec 3]) : v = .cons (v.get .here) .nil := by
  cases v with | cons a t => cases t; rfl

private theorem reference_eq (s : Layout) (w : Tensor (Data s)) (q : Tensor (Vec s.chart.parameters))
    (σ : ℝ) (y : Space3) : (referenceField s).eval (query s w q σ y) =
      .cons (referenceTensor s w σ y) .nil := by
  unfold referenceTensor
  rw [← singleton_repr ((referenceField s).eval (query s w (fun _ => 0) σ y))]
  unfold referenceField
  simp only [pipeMaps,TensorMap.pipeMaps_eval]
  rfl

private theorem samples_eq (s : Layout) (w : Tensor (Data s)) (q : Tensor (Vec s.chart.parameters))
    (σ : ℝ) (y : Space3) : (differences s).eval (query s w q σ y) =
      subtractFields.eval (.cons (familyTensor s w q σ y) (.cons (familyTensor s w (fun _ => 0) σ y)
        (.cons (referenceTensor s w σ y) .nil))) := by
  unfold differences
  simp only [pipeMaps,pairMaps,TensorMap.pipeMaps_eval,TensorMap.pairMaps_eval]
  have hz : (zeroQuery s).eval (query s w q σ y) = query s w (fun _ => 0) σ y := rfl
  rw [hz,reference_eq, singleton_repr ((familyField s).eval (query s w q σ y)),
    singleton_repr ((familyField s).eval (query s w (fun _ => 0) σ y))]
  rfl

private def gate (i j : Fin 3) : ℝ := ((if (i.val : ℤ)-j.val=0 then 1 else 0 : ℤ) : ℝ)

private theorem diff_eval (a b : Slot Γ (Vec 3)) (env : Tuple Tensor Γ) (i : Fin 3) :
    (differenceStep a b).eval env (vecCoord i) = env.get a (vecCoord i) - env.get b (vecCoord i) := by
  have gate_eq (u v : Fin 3) : gate u v = if u=v then 1 else 0 := by
    by_cases e : u=v <;> simp [gate,sub_eq_zero,e,Fin.ext_iff.symm]
  change (∑ u : Coord [3], ∑ v : Coord [3], (env.get a u-env.get b v)*gate i (u 0)*gate i (v 0)) = _
  simp_rw [sumVector]
  change (∑ j : Fin 3, ∑ l : Fin 3, (env.get a (vecCoord j)-env.get b (vecCoord l))*gate i j*gate i l) = _
  simp [gate_eq,mul_ite]

private theorem subtract_eval (a b ref : Tensor (Vec 3)) (i : Fin 3) :
    let out := subtractFields.eval (.cons a (.cons b (.cons ref .nil)))
    out.get .here (vecCoord i) = b (vecCoord i)-ref (vecCoord i) ∧
      out.get (.next .here) (vecCoord i) = a (vecCoord i)-b (vecCoord i) := by
  let env : Tuple Tensor [Vec 3,Vec 3,Vec 3] := .cons a (.cons b (.cons ref .nil))
  let centre := (differenceStep (.next .here) (.next (.next .here))).eval env
  exact ⟨diff_eval (.next .here) (.next (.next .here)) env i,
    diff_eval (.next .here) (.next (.next .here)) (.cons centre env) i⟩

attribute [local irreducible] familyTensor referenceTensor differences

theorem differences_entries (s : Layout) (w : Tensor (Data s)) (q : Fin s.chart.parameters → ℝ)
    (σ : ℝ) (y : Space3) (i : Fin 3) :
    let t := (differences s).eval (query s w (fun u => q (u 0)) σ y)
    t.get .here (vecCoord i) = (familyAt s w 0 σ y-referenceAt s w σ y) i ∧
      t.get (.next .here) (vecCoord i) = (familyAt s w q σ y-familyAt s w 0 σ y) i := by
  dsimp only
  rw [samples_eq]
  exact subtract_eval _ _ _ i

/-- The centre comparison ignores the parameter seed and uses the reference
coefficients in the candidate. -/
theorem centre_eq (s : Layout) (w : Tensor (Data s)) (z : Tensor (Vec s.chart.parameters)) (σ : ℝ) :
    centreDifference s w z σ = fun y => familyAt s w 0 σ y - referenceAt s w σ y := by
  funext y
  ext i
  let p := ((projectSeed s).eval (.cons w (.cons z .nil))).get .here
  change ((differences s).eval (query s w p σ y)).get .here (vecCoord i) = _
  rw [samples_eq]
  exact (subtract_eval _ _ _ i).1

end
end AlpogeBuckmaster.Translation.ShiftEnclosure
