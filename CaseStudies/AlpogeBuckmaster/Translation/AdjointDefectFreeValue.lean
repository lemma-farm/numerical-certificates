import Translation.AdjointDefectDensity
import Translation.AdjointDefectScalars

namespace AlpogeBuckmaster.Translation.AdjointDefectEnclosure

open NumericalCertificates RealNode Breakdown Breakdown.AdjointDefect
open ShiftEnclosure (vectorTensor normSq_eval)
open private scalarAt_read from Translation.AdjointDefectScalars
open private scalar_tuple from Translation.AdjointDefectDensity

noncomputable section

private abbrev Point (P : TensorTy) (k : ℕ) := [P,Vec k,R0,Vec 3]

private def product : TensorMap [R0,R0] [R0] :=
  tensorMap [a,b] =>
    letTensor v : R0 := ∑ᵀ over [a,b] => a*b;
    yieldTensors [v]

private def add : TensorMap [R0,R0] [R0] :=
  tensorMap [a,b] =>
    letTensor v : R0 := ∑ᵀ over [a,b] => a+b;
    yieldTensors [v]

private theorem scalarProduct (a b : ℝ) :
    product.eval (.cons (fun _ => a) (.cons (fun _ => b) .nil)) = .cons (fun _ => a*b) .nil := by
  apply scalar_tuple
  intro o
  change (∑ _ : Coord [], ∑ _ : Coord [], a*b) = _
  simp [Coord]

private theorem scalarAdd (a b : ℝ) :
    add.eval (.cons (fun _ => a) (.cons (fun _ => b) .nil)) = .cons (fun _ => a+b) .nil := by
  change Tuple.cons (F := Tensor) (a := R0) (fun _ => ∑ _ : Coord [], ∑ _ : Coord [], (a+b)) .nil = _
  simp [Coord]

private def norm : TensorMap [Vec 3] [R0] :=
  tensorMap [v] =>
    letTensor x : R0 := ShiftEnclosure.normSq v;
    yieldTensors [x]

private def dataInput (P : TensorTy) (k : ℕ) : TensorMap (Point P k) [P] :=
  tensorMap [w,_q,_σ,_y] => yieldTensors [w]

private def weightedNorms (l : AdjointDefectScalars.Layout P k) (j : Fin k)
    (f : Fin k → TensorMap (Point P k) [Vec 3]) (active : List (Fin k)) :
    TensorMap (Point P k) [R0] :=
  match active with
  | [] => tensorMap [_w,_q,_σ,_y] =>
    letTensor x : R0 := ∑ᵀ over [] => 0;
    yieldTensors [x]
  | i :: rest =>
    let weight := (dataInput P k).pipeMaps ((AdjointDefectScalars.weightMap l j).pipeMaps
      (AdjointDefectScalars.scalarAt i))
    let summand := (weight.pairMaps ((f i).pipeMaps norm)).pipeMaps product
    (summand.pairMaps (weightedNorms l j f rest)).pipeMaps add

/-- The raw free-value density evaluates the finitely many moved tangents
at the same query, weighted by the shared scalar row. -/
def freeValueDensity (l : AdjointDefectScalars.Layout P k) (j : Fin k)
    (f : Fin k → TensorMap (Point P k) [Vec 3]) (field : TensorMap (Point P k) [Vec 3]) :
    TensorMap (Point P k) [R0] :=
  ((weightedNorms l j f (List.finRange k)).pairMaps (field.pipeMaps norm)).pipeMaps product

private theorem norm_eval (v : Space) :
    norm.eval (.cons (vectorTensor v) .nil) = .cons (fun _ => ‖v‖^2) .nil := by
  apply scalar_tuple
  exact normSq_eval (.here : Slot [Vec 3] _) (.cons (vectorTensor v) .nil) v (fun _ => rfl)

private theorem weightedNorms_eval (l : AdjointDefectScalars.Layout P k) (j : Fin k)
    (f : Fin k → TensorMap (Point P k) [Vec 3]) (active : List (Fin k))
    (w : Tensor P) (q : Fin k → ℝ) (σ : ℝ) (y : Space) (v : Fin k → Space)
    (hf : ∀ i, (f i).eval (sampleArgs w q σ y) = .cons (vectorTensor (v i)) .nil) :
    (weightedNorms l j f active).eval (sampleArgs w q σ y) =
      .cons (fun _ => (active.map fun i => AdjointDefectScalars.freeWeight l w j i * ‖v i‖^2).sum) .nil := by
  induction active with
  | nil => rfl
  | cons i rest ih =>
    have input : (dataInput P k).eval (sampleArgs w q σ y) = .cons w .nil := rfl
    simp only [weightedNorms, TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval, input, hf,
      norm_eval, AdjointDefectScalars.weightMap_eval, ih]
    have value : (AdjointDefectScalars.scalarAt i).eval
        (.cons (fun u => AdjointDefectScalars.freeWeight l w j (u 0)) .nil) =
        .cons (fun _ => AdjointDefectScalars.freeWeight l w j i) .nil := by
      apply scalar_tuple
      intro o
      exact scalarAt_read (fun u => AdjointDefectScalars.freeWeight l w j (u 0)) i o
    rw [value]
    simp only [Tuple.append, scalarProduct, scalarAdd, List.map_cons, List.sum_cons]

theorem freeValueDensity_eval (l : AdjointDefectScalars.Layout P k) (j : Fin k)
    (f : Fin k → TensorMap (Point P k) [Vec 3]) (field : TensorMap (Point P k) [Vec 3])
    (w : Tensor P) (q : Fin k → ℝ) (σ : ℝ) (y : Space) (v : Fin k → Space) (z : Space)
    (hf : ∀ i, (f i).eval (sampleArgs w q σ y) = .cons (vectorTensor (v i)) .nil)
    (hz : field.eval (sampleArgs w q σ y) = .cons (vectorTensor z) .nil) :
    (freeValueDensity l j f field).eval (sampleArgs w q σ y) =
      .cons (fun _ => (∑ i, AdjointDefectScalars.freeWeight l w j i * ‖v i‖^2) * ‖z‖^2) .nil := by
  simp only [freeValueDensity, TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval,
    weightedNorms_eval l j f _ w q σ y v hf, hz, norm_eval]
  have hsum (g : Fin k → ℝ) : ((List.finRange k).map g).sum = ∑ i, g i := by
    rw [← List.sum_toFinset g (List.nodup_finRange _)]
    congr
    ext i
    simp
  rw [hsum]
  simp only [Tuple.append, scalarProduct]


def freeValueLayout (layout : EnergyLayout P shells k) (l : AdjointDefectScalars.Layout P k)
    (j : Fin k) (f : Fin k → TensorMap (Point P k) [Vec 3]) (field : TensorMap (Point P k) [Vec 3]) :
    EnergyLayout P shells k :=
  layout.withDensity (freeValueDensity l j f field)

attribute [local irreducible] freeValueDensity

/-- Connect the weighted raw value sampler with its exact radial paper energy. -/
def freeValueEnergy (layout : EnergyLayout P shells k) (l : AdjointDefectScalars.Layout P k)
    (j : Fin k) (f : Fin k → TensorMap (Point P k) [Vec 3]) (field : TensorMap (Point P k) [Vec 3])
    (w : (energyCertificate (freeValueLayout layout l j f field)).witness)
    (Q : Set (Fin k → ℝ)) (v : (Fin k → ℝ) → Fin k → ℝ → Space → Space) (z : ℝ → Space → Space)
    (weight : ∀ i, 0 ≤ AdjointDefectScalars.freeWeight l w.val j i)
    (hf : ∀ q ∈ Q, ∀ σ y i, (f i).eval (sampleArgs w.val q σ y) = .cons (vectorTensor (v q i σ y)) .nil)
    (hz : ∀ q ∈ Q, ∀ σ y, field.eval (sampleArgs w.val q σ y) = .cons (vectorTensor (z σ y)) .nil)
    (origin : vectorEntry (read layout.knots w.val) 0 = 0)
    (ordered : ∀ i < shells+1, vectorEntry (read layout.knots w.val) i <
      vectorEntry (read layout.knots w.val) (i+1)) :
    EnergyChecks w.val shells Q (fun q σ y =>
      (∑ i, AdjointDefectScalars.freeWeight l w.val j i * ‖v q i σ y‖^2) * ‖z σ y‖^2)
      (cap layout w.val) := by
  refine ⟨freeValueLayout layout l j f field, w.property, origin, ordered, rfl, ?_⟩
  intro q hq σ _ y
  apply le_of_eq
  symm
  apply density_sample_eq
  · exact freeValueDensity_eval l j f field w.val q σ y (fun i => v q i σ y) (z σ y) (hf q hq σ y) (hz q hq σ y)
  · exact mul_nonneg (Finset.sum_nonneg (fun i _ => mul_nonneg (weight i) (sq_nonneg _))) (sq_nonneg _)

end
end AlpogeBuckmaster.Translation.AdjointDefectEnclosure
