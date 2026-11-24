import Translation.AssemblyPotentialNativeProfilePullbackSchedule
import Translation.AssemblyPotentialNativeProfileLow
import Translation.AssemblyPotentialNativeProfileProgram
import Translation.AssemblyCellCouplingStatic

namespace AlpogeBuckmaster.Translation.AssemblyPotential.ProfileProgram

open NumericalCertificates RealNode ComplexNode TreeCandidate.Program
open Breakdown.CertCell CellCalculus Assembly CellCalculusRecord
open AssemblyCellBlocks.Packed AssemblyGamma AssemblyRows
open CellReductionCredit (constant constant_eval)
open CellCalculusRecord.FiniteLayout (basisDegree)
open TreeCandidate.Packed (complexMatrix)
open private identityView from Translation.AssemblyPotentialNativeProfilePullbackSchedule
noncomputable section
set_option maxRecDepth 2200
set_option maxHeartbeats 1200000
set_option hygiene false
set_option allowUnsafeReducibility true in
attribute [local reducible] FiniteLayout.withCharges FiniteLayout.decodeWithPins FiniteLayout.decode
  CellCalculusRecord.Layout.mesh CellCalculusLayout.mesh CellMesh.decodeMesh
  TreeRowNative.nativeCell CellCalculusRecord.withPinProfiles

variable {n k : ℕ} {P : TensorTy} {shift : RowShift.Layout n}
  (l : FiniteLayout P shift k) {p : CellPlan n} (a : p.Inputs P l.rowCount k)

variable (w : Tensor P) (D : CellLayerData k C e m)
    (same : l.toLayout.mesh w = D.mesh) (K : Fin D.mesh.count)

local notation "Q" => l.withCharges w D same
local notation "rec₀" => l.decodeWithPins w D same
local notation "K₀" => TreeRowNative.nativeCell l w D same K
local notation "ix" => l.paperRow w D same K
local notation "pot" => AssemblyCouplingPacked.decode (a.couplingLayout l w D same) w

theorem bandProjectionView_at (u x : CellVars Q rec₀ K) :
    read (bandProjectionView l a K₀) w (pairCoord (ix u) (ix x)) =
      ((pot).potential K).bandProjection u x := by
  rw [bandProjectionView, read_pipeMaps]
  rfl

theorem profileProjectionView_at (upper : Bool) (u x : CellVars Q rec₀ K) :
    read (profileProjectionView l a upper K₀) w (pairCoord (ix u) (ix x)) =
      if upper then (1 - ((pot).potential K).bandProjection) u x
      else ((pot).potential K).bandProjection u x := by
  cases upper
  · exact bandProjectionView_at l a w D same K u x
  · simp only [profileProjectionView, ite_true, read_pairKernel, NativeTensor.combine_eval]
    erw [identityView, NativeTensor.tabulate_eval, rowRealMap_eval, constant_eval,
      bandProjectionView_at l a w D same K u x, Matrix.sub_apply]
    have diag : (1 : Matrix (CellVars Q rec₀ K) (CellVars Q rec₀ K) ℂ) u x =
        if u = x then 1 else 0 := Matrix.one_apply
    erw [diag]
    have left : (pairCoord (ix u) (ix x) 0).val = (ix u).val := rfl
    have right : (pairCoord (ix u) (ix x) 1).val = (ix x).val := rfl
    rw [left, right]
    by_cases h : u = x
    · subst x
      simp
    · have neq : (ix u).val ≠ (ix x).val := fun hval => h ((ix).injective (Fin.ext hval))
      simp [h, neq]

theorem projectedProfileColumn_poly (upper : Bool) (ι : D.mesh.resolved K) (j : Fin 12)
    (x : CellVars Q rec₀ K) (radial height : Basis P (basisDegree shift K₀))
    (basis : (⟨read radial w, read height w⟩ : EnergyLeaf.BasisTables _).Matches
      ((rec₀).layouts K).bases) :
    columnPoly (projectedProfileColumn l a upper K₀ ι.val j (ix x) radial height) w =
      if upper then upperProfilePoly pot K ι j x else bandProfilePoly pot K ι j x := by
  classical
  rw [projectedProfileColumn, sumColumns_poly, ← (ix).sum_comp]
  simp only [scaleColumn_poly, NativeTensor.entry_eval]
  have low (u : CellVars Q rec₀ K) :
      columnPoly (lowProfileColumn l K₀ ι.val j (ix u) radial height) w =
        lowProfilePoly (D := Q) (R := rec₀) K ι j u :=
    lowProfileColumn_poly l w D same K ι j u radial height basis
  let proj : Matrix (CellVars Q rec₀ K) (CellVars Q rec₀ K) ℂ :=
    if upper then 1 - ((pot).potential K).bandProjection else ((pot).potential K).bandProjection
  have projEval (u : CellVars Q rec₀ K) :
      read (profileProjectionView l a upper K₀) w (pairCoord (ix u) (ix x)) = proj u x := by
    have h := profileProjectionView_at l a w D same K upper u x
    cases upper
    · exact h
    · exact h
  calc
    _ = ∑ u : CellVars Q rec₀ K, MvPolynomial.C (proj u x) * lowProfilePoly (D := Q) (R := rec₀) K ι j u :=
      Finset.sum_congr rfl (fun u _ => congrArg₂ (fun m p => MvPolynomial.C m * p) (projEval u) (low u))
    _ = _ := by cases upper <;> rfl

end
end AlpogeBuckmaster.Translation.AssemblyPotential.ProfileProgram
