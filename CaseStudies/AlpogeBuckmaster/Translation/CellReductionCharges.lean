import Translation.CellReductionRecord
import Translation.CellChargeBound

namespace AlpogeBuckmaster.Translation.CellReduction
open NumericalCertificates RealNode Breakdown Breakdown.CertCell Breakdown.CertCell.CellCalculus
open Breakdown.CellCert.CellAnalysis
open CellCalculusRecord (FiniteLayout)
noncomputable section

private theorem mesh_at {M N : CellMesh} (same : M = N) (K : Fin N.count) :
    let i := K.cast (congrArg CellMesh.count same).symm
    M.box i = N.box K ∧ M.resolved i = N.resolved K := by
  subst M
  exact ⟨rfl, rfl⟩

/-- The reference evaluators read the reference, Hessian, and mean Fourier
mode used by the assembled paper data. Walls and charge tables are derived. -/
structure ReferenceAgreement (a : CellChargeBound.Layout P n) (w : Tensor P)
    (D : CellLayerData k C e m) : Prop where
  given : D.given = ShiftEnclosure.referenceAt a.shift (CellChargeBound.shiftTable a w)
  hessian : ∀ (K : Fin D.mesh.count) (p : ℝ × ℝ), p ∈ (D.mesh.box K).rect → ∀ σ θ : ℝ,
    let y := cylPoint p.1 θ p.2
    CellChargeBound.hessianTable a w σ y = FarFieldVort.hessianTensor (DefectFields.hessian (D.givenHess σ y))
  mean : ∀ (K : Fin D.mesh.count) (p : ℝ × ℝ), p ∈ (D.mesh.box K).rect →
    CellChargeBound.meanTable a w p =
      fun x => labelGrad D.azimuthOrder (0,0) (vorticityGradOf D.givenHess) p (x 0,x 1)

variable {P : TensorTy} {n k : ℕ} {s : RowShift.Layout n}

theorem recordChargeBound (l : FiniteLayout P s k) (domain : Region P [Vec k])
    (c : CoefficientFields P s k) (ch : ChargeFields P) (b : BasisFields P n)
    (w : Tensor P) (passed : (recordPrograms l domain c ch b).Checked w)
    (D : CellLayerData k C e m) (same : l.toLayout.mesh w = D.mesh)
    (ref : ReferenceAgreement (recordPrograms l domain c ch b).charge w D) :
    let Q := l.withCharges w D same
    ∀ K, IsChargeBound Q.azimuthOrder (Q.mesh.box K) (Q.mesh.resolved K)
      Q.given Q.givenHess (Q.charges (some K)) := by
  intro Q
  let a := recordPrograms l domain c ch b
  let count : Q.mesh.count = n := (congrArg CellMesh.count same).symm
  let atCell (K : Fin Q.mesh.count) := mesh_at (N := Q.mesh) same K
  have link : CellChargeBound.EvaluatorLinks a.charge w Q count := by
    refine ⟨?_,?_,ref.given,?_,ref.hessian,ref.mean⟩
    · intro K
      exact (recordWalls_eq l w (K.cast count)).trans (atCell K).1
    · intro K
      exact (atCell K).2
    · intro K i p _
      let index := K.cast count
      let label : (s.mesh.cells index).resolved := i
      let M := (l.toLayout.mesh w).box index
      let vals := (l.charges w).modeCharges index M
      have value (j : Fin 4) : CellChargeBound.chargeValue ((recordSource l c).charges index label) w p j =
          CellLeafBounds.charges (vals.curl label p) (vals.product label p) (vals.gradient label p)
            (vals.length label p) (vecCoord j) :=
        congrArg (fun t : Tuple Tensor [Vec 4] => t.get .here (vecCoord j))
          (recordCharges_eval l c w index label p)
      have vals_eq : vals = Q.charges (some K) := by
        change (l.charges w).modeCharges index M = (l.charges w).modeCharges index (Q.mesh.box K)
        exact congrArg ((l.charges w).modeCharges index) (atCell K).1
      change CellChargeBound.chargeValue _ w p 0 = (Q.charges (some K)).curl i p ∧
        CellChargeBound.chargeValue _ w p 1 = (Q.charges (some K)).product i p ∧
        CellChargeBound.chargeValue _ w p 2 = (Q.charges (some K)).gradient i p
      rw [← vals_eq]
      exact ⟨value 0, value 1, value 2⟩
  exact CellChargeBound.charges_valid_of_passes a.charge w passed.charge Q count link

end
end AlpogeBuckmaster.Translation.CellReduction
