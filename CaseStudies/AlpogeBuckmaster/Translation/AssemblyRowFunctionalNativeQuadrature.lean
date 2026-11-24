import Translation.AssemblyRowFunctionalNativePair
import Translation.AssemblyRowFunctionalNativeOwnScalar
import Translation.AssemblyRowFunctionalNativeStack
import Translation.AssemblyRowMapQuadrature

namespace AlpogeBuckmaster.Translation.AssemblyRows

open NumericalCertificates RealNode ComplexNode TreeCandidate.Program
open Breakdown.CertCell Assembly CellCalculus Breakdown.CellCert.CellAnalysis
open CellReductionCredit (constant constant_eval scalarCoord)
noncomputable section

variable {P : TensorTy} {d : Fin 3 → ℕ} {e : ℕ}

def actuatorColumnView (actuator : (c : Fin 3) → Values P (CMat (d c+1) (d c+1)))
    (test : Fin 3 → Values P (CMat (e+1) (e+1))) (walls : Fin 4 → Values P R0) : RowComplexMap P :=
  rowFiniteSum (List.ofFn fun c =>
    rowPairView (actuator c) (test c) (walls 0) (walls 1) (walls 2) (walls 3))

theorem actuatorColumnView_at {D : CellLayerData k C nE nM}
    (K : Fin D.mesh.count) (label : ℤ × ℤ) (l : Fin k)
    (p : Fin 3 → CellPoly) (actuator : (c : Fin 3) → Values P (CMat (d c+1) (d c+1)))
    (test : Fin 3 → Values P (CMat (e+1) (e+1))) (walls : Fin 4 → Values P R0)
    (w : Tensor P)
    (ha : ∀ c, cellPolyFromMatrix (d c) (read (actuator c) w) = actuatorModelPoly D K label l c)
    (ht : ∀ c, cellPolyFromMatrix e (read (test c) w) = p c)
    (h₁ : read (walls 0) w = fun _ => (D.mesh.box K).r₁)
    (h₂ : read (walls 1) w = fun _ => (D.mesh.box K).r₂)
    (h₃ : read (walls 2) w = fun _ => (D.mesh.box K).z₁)
    (h₄ : read (walls 3) w = fun _ => (D.mesh.box K).z₂) :
    rowComplexAt (actuatorColumnView actuator test walls) w = finiteActuatorRow D K label p l := by
  simp only [actuatorColumnView, rowFiniteSum_eval, List.map_ofFn, List.sum_ofFn, Function.comp_apply,
    finiteActuatorRow]
  apply Finset.sum_congr rfl
  intro c _
  unfold rowComplexAt
  rw [rowPairView_at _ _ _ _ _ _ _ _ h₁ h₂ h₃ h₄, ha, ht]

/-- Stitch the three kinds of quadrature into the exact finite row matrix.
Own modes use the selected test label; all face, coupling and actuator
formulas use the same common column addresses. -/
def quadratureView {D : CellLayerData k C nE nM} {R : CellCalculusEntry D}
    (K : Fin D.mesh.count) (vars : CellVars D R K ≃ Fin n) (rowLabel : Fin r → ℤ × ℤ)
    (own cross : Fin r → (ι : D.mesh.resolved K) → ((R.layouts K).layout ι.1).Datum → RowComplexMap P)
    (actuator : Fin r → Fin k → RowComplexMap P) : Values P (CMat r n) :=
  let entry (i : Fin r) (v : Fin n) :=
    match vars.symm v with
    | .inl (.inl ⟨ι, d⟩) =>
      if ι.1 = rowLabel i then rowAddMap (own i ι d) (cross i ι d) else cross i ι d
    | .inr (.inl l) => actuator i l
    | _ => rowRealMap (constant 0)
  RowMapProgram.stack fun i j =>
    (rowComponentMap false (entry i j), rowComponentMap true (entry i j))

theorem quadratureView_at {D : CellLayerData k C nE nM} {R : CellCalculusEntry D}
    {A : AssemblyEntry D R} {degree count : Fin D.mesh.count → ℕ}
    (degrees : CrossDegreeBounds A degree) (basis : ∀ K, EnergyLeaf.BasisTables (count K))
    (K : Fin D.mesh.count) (vars : CellVars D R K ≃ Fin n)
    (own cross : Fin (A.blocks K).rowCount → (ι : D.mesh.resolved K) →
      ((R.layouts K).layout ι.1).Datum → RowComplexMap P)
    (actuator : Fin (A.blocks K).rowCount → Fin k → RowComplexMap P) (w : Tensor P)
    (hown : ∀ i ι d, ι.1 = (A.blocks K).rowLabel i → rowComplexAt (own i ι d) w =
      finiteOwnRowVector ((R.layouts K).layout ι.1) (basis K) (labelAzimuth D.azimuthOrder ι.1 : ℝ)
        (2 * Real.pi * (labelTime ι.1 : ℝ) * D.model.periodInverse) (rowTestPoly D K (A.blocks K) i) d)
    (hcross : ∀ i ι d, rowComplexAt (cross i ι d) w = finiteCouplingRowVector degrees K i ι (basis K) d)
    (hactuator : ∀ i l, rowComplexAt (actuator i l) w =
      finiteActuatorRow D K ((A.blocks K).rowLabel i) (rowTestPoly D K (A.blocks K) i) l) :
    read (quadratureView K vars (A.blocks K).rowLabel own cross actuator) w =
      fun o => finiteRowFunctionalMatrix degrees basis K (o 0) (vars.symm (o 1)) := by
  funext o
  let i : Fin (A.blocks K).rowCount := o 0
  let j : Fin n := o 1
  have eta : pairCoord i j = o := by
    funext t
    exact Fin.cases rfl (fun t => Fin.cases rfl (fun t => t.elim0) t) t
  rw [← eta]
  unfold quadratureView
  rw [RowMapProgram.stack_at]
  simp only [rowComponentMap_eval, Bool.false_eq_true, ↓reduceIte,
    Complex.eta]
  change _ = finiteRowFunctionalMatrix degrees basis K i (vars.symm j)
  cases vars.symm j with
  | inl row =>
    cases row with
    | inl indexed =>
      rcases indexed with ⟨ι, d⟩
      by_cases h : ι.1 = (A.blocks K).rowLabel i
      · simp [h, finiteRowFunctionalMatrix, hown i ι d h, hcross]
      · simp [h, finiteRowFunctionalMatrix, hcross]
    | inr p => simp [finiteRowFunctionalMatrix]
  | inr other =>
    cases other with
    | inl l => simp [finiteRowFunctionalMatrix, hactuator]
    | inr q => simp [finiteRowFunctionalMatrix]

end
end AlpogeBuckmaster.Translation.AssemblyRows
