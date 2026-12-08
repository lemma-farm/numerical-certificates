import Translation.AssemblyGammaNativeSourceProgram
import Translation.AssemblyGammaNativeRangeRowAlignment
import Translation.AssemblyGammaNativePin
import Translation.AssemblyGammaNativeColumnSlices
import Translation.AssemblyGammaNativePinAffine
import Translation.AssemblyEliminationBandProjection

namespace AlpogeBuckmaster.Translation.AssemblyGamma
open NumericalCertificates RealNode ComplexNode TreeCandidate.Program
open Breakdown.CertCell CellCalculus Assembly CellCalculusRecord
open Breakdown.CellCert.CellAnalysis CellPolynomials
open AssemblyCellBlocks AssemblyCellBlocks.Packed AssemblyElimination
open AssemblyRows (rowRealMap rowMulMap rowComplexAt)
open CellReductionCredit (ScalarMap constant scalarAt)
open CellReductionPivot (binary)
open private endpoints_at from Translation.AssemblyGammaNativeProgram
noncomputable section

set_option maxHeartbeats 350000
set_option maxRecDepth 2500
set_option hygiene false
set_option quotPrecheck false

variable {P : TensorTy} {shift : RowShift.Layout n} {k : ℕ}

theorem nativeWeightSlot_eq (l : FiniteLayout P shift k) (K : Fin n) (i : Fin (l.rowCount K)) (g : Weight k) :
    nativeWeightSlot l K i = some g ↔ i = weightFor l K g := by
  unfold nativeWeightSlot weightFor
  cases h : (l.cellRow K).symm i with
  | inl a =>
    have e : i = l.cellRow K (.inl a) := ((l.cellRow K).apply_symm_apply i).symm.trans (congrArg _ h)
    rw [e]
    simp
  | inr g' =>
    have e : i = l.cellRow K (.inr g') := ((l.cellRow K).apply_symm_apply i).symm.trans (congrArg _ h)
    rw [e]
    simp

/-- The native actuator and pin coordinates are the same summand as the
paper pairing weights. -/
theorem paperWeightFor (l : FiniteLayout P shift k) (w : Tensor P) (D : CellLayerData k C e m)
    (same : l.toLayout.mesh w = D.mesh) (K : Fin D.mesh.count) (g : Weight k) :
    l.paperRow w D same K (.inr g) = weightFor l (K.cast (congrArg CellMesh.count same).symm) g := by
  rw [← nativePaperRow_eq (l := l) w D same K]
  rfl

theorem nativeWeightSlot_paper (l : FiniteLayout P shift k) (w : Tensor P) (D : CellLayerData k C e m)
    (same : l.toLayout.mesh w = D.mesh) (K : Fin D.mesh.count)
    (v : CellVars (l.withCharges w D same) (l.decodeWithPins w D same) K) :
    nativeWeightSlot l (K.cast (congrArg CellMesh.count same).symm) (l.paperRow w D same K v) =
      match v with | .inl _ => none | .inr g => some g := by
  cases v with
  | inr g =>
    exact (nativeWeightSlot_eq _ _ _ _).mpr (paperWeightFor l w D same K g)
  | inl v =>
    cases h : nativeWeightSlot l (K.cast (congrArg CellMesh.count same).symm)
        (l.paperRow w D same K (.inl v)) with
    | none => exact h
    | some g =>
      rw [nativeWeightSlot_eq, ← paperWeightFor l w D same K g] at h
      exact (Sum.inl_ne_inr ((l.paperRow w D same K).injective h)).elim

theorem pullback_weight (D : CellLayerData k C e m) (R : CellCalculusEntry D)
    (K : Fin D.mesh.count) (F : Weight k → Poly) (v : CellVars D R K) :
    pullback (weightMap K) F v =
      match v with
      | .inl _ => 0
      | .inr g => MvPolynomial.C (weightValue g : ℂ) * F g := by
  classical
  cases v with
  | inl v => simp [pullback,weightMap,weightColumn]
  | inr g =>
    unfold pullback weightMap weightColumn
    simp only [Sum.inr.injEq, apply_ite, map_zero, ite_mul,zero_mul,
      Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    cases g <;> norm_num [weightValue]

theorem scalePoly_eq (a : ScalarMap P) (f : Values P (PolyTensor d)) (w : Tensor P) :
    tensorPolynomial (read (scalePoly a f) w) =
      MvPolynomial.C (scalarAt a w : ℂ) * tensorPolynomial (read f w) := by
  simp only [tensorPolynomial, scalePoly, physical, NativeTensor.tabulate_eval, AssemblyRows.rowBinaryMap_eval,
    ite_true, AssemblyRows.rowRealMap_eval, NativeTensor.entry_eval, map_mul, Finset.mul_sum, mul_assoc]

theorem padPoly_eq (d e : ℕ) (h : d ≤ e) (f : Values P (PolyTensor d)) (w : Tensor P) :
    tensorPolynomial (read (padPoly d e f) w) = tensorPolynomial (read f w) := by
  rw [padPoly, read_pipeMaps]
  exact physical_pad (read f w) h

theorem nativeSource_poly (l : FiniteLayout P shift k) (w : Tensor P) (D : CellLayerData k C e m)
    (same : l.toLayout.mesh w = D.mesh) (K : Fin D.mesh.count) (ι : Label) (j : Fin 12)
    (v : CellVars (l.withCharges w D same) (l.decodeWithPins w D same) K) :
    let K' : Fin n := K.cast (congrArg CellMesh.count same).symm
    tensorPolynomial (read (nativeSource l K' ι (l.paperRow w D same K v) j) w) =
      (l.profiles w (l.withCharges w D same) same).source K ι v j := by
  intro K'
  have z : read (NativeTensor.zero (P := P) (s := [l.pairDegree+1,l.pairDegree+1])) w = 0 :=
    funext (NativeTensor.zero_eval w)
  unfold nativeSource Profiles.source
  split_ifs with h
  · rw [nativeWeightSlot_paper l w D same K v,
      pullback_weight (l.withCharges w D same) (l.decodeWithPins w D same) K _ v]
    cases v with
    | inl v => simp [z, tensorPolynomial_zero]
    | inr g =>
      rw [scalePoly_eq]
      erw [profileSlice_poly l w (l.withCharges w D same) same K ι ⟨j.val,h⟩ g]
      rw [CellReductionPivot.binary_eval, CellReductionCredit.constant_eval,
        CellReductionCredit.constant_eval, ← mul_assoc, ← map_mul]
      congr 2
      norm_num [CellReductionPivot.Arithmetic.scalar, Complex.ofReal_div, div_eq_mul_inv, mul_comm]
  · rw [z, tensorPolynomial_zero]

theorem physicalBandView_poly (l : FiniteLayout P shift k) {p : CellPlan n}
    (v : p.Inputs P l.rowCount k) (w : Tensor P) (D : CellLayerData k C e m)
    (same : l.toLayout.mesh w = D.mesh) (K : Fin D.mesh.count) (ι : Label) (j : Fin 12)
    (i : CellVars (l.withCharges w D same) (l.decodeWithPins w D same) K) :
    let K' : Fin n := K.cast (congrArg CellMesh.count same).symm
    tensorPolynomial (read (physicalBandView l v K' ι (l.paperRow w D same K i) j) w) =
      reference (D.mesh.box K) ((bandFields (p.axes l w D same) (v.blockTables l w D same) K).pairing ι i j) := by
  intro K'
  let f := p.bandSourceView v K' .pairing ι (l.paperRow w D same K i) j
  unfold physicalBandView TreeCandidate.Program.read
  rw [TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval, readTuple f, endpoints_at l w same K]
  let box := D.mesh.box K
  change tensorPolynomial (((referenceToPhysical (p.degree K')).eval
    (.cons (read f w) (.cons (fun _ => box.r₁) (.cons (fun _ => box.r₂)
      (.cons (fun _ => box.z₁) (.cons (fun _ => box.z₂) .nil)))))).get .here) = _
  rw [referenceToPhysical_eval]
  unfold tensorPolynomial
  refine (referencePhysicalCoefficients_poly (D.mesh.box K) (read f w)).trans ?_
  congr 1
  funext a b
  exact p.bandSourceView_at l w D same v K .pairing ι _ j a b

theorem source_of_vanish (l : FiniteLayout P shift k) {p : CellPlan n}
    (v : p.Inputs P l.rowCount k) (w : Tensor P) (D : CellLayerData k C e m)
    (same : l.toLayout.mesh w = D.mesh) (K : Fin D.mesh.count) (ι : Label) (j : Fin 12)
    (i : CellVars (l.withCharges w D same) (l.decodeWithPins w D same) K)
    (check : TreeGauge.EntriesVanish (read (nativeSourceResidual l v (K.cast (congrArg CellMesh.count same).symm)
      ι (l.paperRow w D same K i) j) w)) :
    reference (D.mesh.box K) ((bandFields (p.axes l w D same) (v.blockTables l w D same) K).pairing ι i j) =
      (l.profiles w (l.withCharges w D same) same).source K ι i j := by
  let K' : Fin n := K.cast (congrArg CellMesh.count same).symm
  let a := physicalBandView l v K' ι (l.paperRow w D same K i) j
  let b := nativeSource l K' ι (l.paperRow w D same K i) j
  let d := max (p.degree K') l.pairDegree
  rw [← physicalBandView_poly l v w D same K ι j i, ← nativeSource_poly l w D same K ι j i]
  rw [← padPoly_eq _ d (Nat.le_max_left _ _) a w, ← padPoly_eq _ d (Nat.le_max_right _ _) b w]
  unfold tensorPolynomial
  apply congrArg (physical (d := d))
  funext u t
  have hzero := check.at u t
  change read (((padPoly _ d a).pairMaps (padPoly _ d b)).pipeMaps
    (NativeTensor.combine true)) w (pairCoord u t) = 0 at hzero
  rw [read_pairKernel, NativeTensor.combine_eval] at hzero
  exact sub_eq_zero.mp hzero

end
end AlpogeBuckmaster.Translation.AssemblyGamma
