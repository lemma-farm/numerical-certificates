import Translation.AssemblyPotentialNativeCharges
import Translation.CellChargeBound
import Translation.CellReductionRecord

namespace AlpogeBuckmaster.Translation.AssemblyPotential
open NumericalCertificates RealNode ComplexNode Breakdown Breakdown.CertCell CellCalculus
open Breakdown.CellCert.CellAnalysis (cylPoint)
open CellCalculusRecord (FiniteLayout project projection_tuple)
open private rowValue box_at from Translation.AssemblyPotentialNativeCharges
open private fold_mem from Translation.CellChargeBound
noncomputable section

variable {shift : RowShift.Layout n} (l : FiniteLayout P shift k)

def regionCharge (K : Fin n) (row : Fin (l.chargeRows + 1)) :
    TensorMap [P,R0,R0] [Vec 4] :=
  EntryChargeData.modeFieldsOnInput row (l.chargeCorners K) (l.toLayout.endpoints K)

/-- Use the closed rectangle and physical charge maps for every explicit
row, including the fallback shared by labels absent from the dictionary. -/
def regionRows (s : CellChargeBound.Layout P n) : List (Region P CellChargeBound.Tests) :=
  (List.finRange n).flatMap fun K => (List.finRange (l.chargeRows + 1)).map fun row =>
    CellChargeBound.rowAtCharge s K (regionCharge l K row)

def regionCertificate (s : CellChargeBound.Layout P n) : Certificate P CellChargeBound.Tests where
  premise := CellChargeBound.premise
  conclusion := (regionRows l s).foldr Region.inter ⟨[], .ret .nil⟩

private theorem regionRow_pass (s : CellChargeBound.Layout P n) (w : Tensor P)
    (pass : IncludedAt w (regionCertificate l s).premise (regionCertificate l s).conclusion)
    (K : Fin n) (row : Fin (l.chargeRows + 1)) :
    IncludedAt w CellChargeBound.premise (CellChargeBound.rowAtCharge s K (regionCharge l K row)) := by
  intro x hx
  apply fold_mem w x (regionRows l s) _ (pass x hx)
  exact List.mem_flatMap.mpr ⟨K, List.mem_finRange K,
    List.mem_map.mpr ⟨row, List.mem_finRange row, rfl⟩⟩

private theorem regionCharge_eval (w : Tensor P) (D : CellLayerData k C e m)
    (same : l.toLayout.mesh w = D.mesh) (K : Fin D.mesh.count) (row : Fin (l.chargeRows+1))
    (p : ℝ × ℝ) (field : Fin 4) :
    CellChargeBound.chargeValue (regionCharge l (K.cast (congrArg CellMesh.count same).symm) row)
      w p field = rowValue l w D same K row (field.castLE (by decide)) p := by
  let J : Fin n := K.cast (congrArg CellMesh.count same).symm
  let B := D.mesh.box K
  have eq : (l.toLayout.mesh w).box J = B := box_at same K
  have endpoints : (l.toLayout.endpoints J).eval (.cons w .nil) =
      .cons (fun _ => B.r₁) (.cons (fun _ => B.r₂) (.cons (fun _ => B.z₁) (.cons (fun _ => B.z₂) .nil))) := by
    rw [l.toLayout.endpoints_eq w J, eq]
  have ev := EntryChargeData.modeFieldsOnInput_eval row (l.chargeCorners J) (l.toLayout.endpoints J)
    w ((l.charges w).corners J) B.r₁ B.r₂ B.z₁ B.z₂ p (projection_tuple _ _) endpoints
  unfold CellChargeBound.chargeValue CellChargeBound.chargeTable regionCharge FarField.planeInput
  change ((EntryChargeData.modeFieldsOnInput row (l.chargeCorners J) (l.toLayout.endpoints J)).eval
    (.cons w (.cons (fun _ => p.1) (.cons (fun _ => p.2) .nil)))).get .here (vecCoord field) = _
  rw [ev]
  fin_cases field <;> rfl

attribute [local irreducible] Region.Mem TensorMap.eval FarFieldVort.meanArguments
  FarFieldVort.waveArguments ShiftEnclosure.referenceAt

/-- Interpret the native charge rows using the same reference, mean and
Cartesian Hessian as the paper layer. -/
theorem regionRows_of_pass (s : CellChargeBound.Layout P n) (w : Tensor P)
    (pass : IncludedAt w (regionCertificate l s).premise (regionCertificate l s).conclusion)
    (D : CellLayerData k C e m) (same : l.toLayout.mesh w = D.mesh)
    (walls : s.walls = CellReduction.recordWalls l)
    (given : D.given = ShiftEnclosure.referenceAt s.shift (CellChargeBound.shiftTable s w))
    (hessian : ∀ σ y, CellChargeBound.hessianTable s w σ y =
      FarFieldVort.hessianTensor (DefectFields.hessian (D.givenHess σ y)))
    (mean : ∀ p, CellChargeBound.meanTable s w p = fun a =>
      labelGrad D.azimuthOrder (0,0) (vorticityGradOf D.givenHess) p (a 0,a 1)) :
    RegionRows l w D same := by
  let J (K : Fin D.mesh.count) : Fin n := K.cast (congrArg CellMesh.count same).symm
  let M p a b := labelGrad D.azimuthOrder (0,0) (vorticityGradOf D.givenHess) p (a,b)
  have checked (K : Fin D.mesh.count) (row : Fin (l.chargeRows+1)) (p : ℝ × ℝ)
      (hp : p ∈ (D.mesh.box K).rect) (ε : ℝ) (he : 0 < ε) (σ θ : ℝ) (seed : Space)
      (v : Fin 3 → ℂ) (u : Space) :
      CellChargeBound.RowChecks s (regionCharge l (J K) row) w ε p σ θ seed v u := by
    apply CellChargeBound.checks_of_charge_pass s w (J K) _ (regionRow_pass l s w pass (J K) row)
      ε he p _ σ θ seed v u
    have eq : (l.toLayout.mesh w).box (J K) = D.mesh.box K := box_at same K
    rwa [walls, CellReduction.recordWalls_eq, eq]
  have charge (K : Fin D.mesh.count) (row : Fin (l.chargeRows+1)) (p : ℝ × ℝ) (j : Fin 4) :
      CellChargeBound.chargeValue (regionCharge l (J K) row) w p j =
        rowValue l w D same K row (j.castLE (by decide)) p := regionCharge_eval l w D same K row p j
  constructor
  · intro K row p hp σ θ u
    apply weakMargins_of_nonneg
    intro _
    apply sub_nonneg.mpr
    let y := cylPoint p.1 θ p.2
    have curl : CellChargeBound.chargeValue (regionCharge l (J K) row) w p 0 =
        rowValue l w D same K row 0 p := charge K row p 0
    have hs := (checked K row p hp 1 zero_lt_one σ θ 0 0 0).step_pos
    have sign : 0 ≤ rowValue l w D same K row 0 p := by
      apply (nonnegative_iff_positive_slack _).2
      intro ε he
      rw [← curl]
      exact (checked K row p hp ε he σ θ 0 0 0).curl_margin
    apply FarFieldStrain.strain_of_secants D.given σ y hs sign _ u
    intro seed ε he
    have test := (checked K row p hp ε he σ θ seed 0 0).strain
    rw [FarFieldStrain.referenceSecants_eval, curl, ← given] at test
    exact test
  · intro K row p hp u
    apply weakMargins_of_nonneg
    intro _
    apply sub_nonneg.mpr
    have product : CellChargeBound.chargeValue (regionCharge l (J K) row) w p 1 =
        rowValue l w D same K row 1 p := charge K row p 1
    refine (FarFieldVort.mean_iff_opBound (M p) _).1 ?_ u
    intro v ε he
    have test := (checked K row p hp ε he 0 0 0 v 0).mean
    rw [mean p, product] at test
    simpa only [FarFieldVort.meanArguments, M] using test
  · intro K row p hp σ θ u
    apply weakMargins_of_nonneg
    intro _
    apply sub_nonneg.mpr
    let y := cylPoint p.1 θ p.2
    have gradient : CellChargeBound.chargeValue (regionCharge l (J K) row) w p 2 =
        rowValue l w D same K row 2 p := charge K row p 2
    apply (FarFieldVort.wave_iff_bound (D.givenHess σ y) (M p) θ u _).1
    intro ε he
    have test := (checked K row p hp ε he σ θ 0 0 u).wave
    rw [hessian, mean p, gradient] at test
    simpa only [FarFieldVort.waveArguments, M, y] using test

end
end AlpogeBuckmaster.Translation.AssemblyPotential
