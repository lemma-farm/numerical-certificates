import Translation.CellReductionModelDomain
import Translation.AdjointDefectFreeSecants
import Translation.CellBoxReplayErrors
import Translation.CellModelSplitModelEval

namespace AlpogeBuckmaster.Translation.CellReduction.Model
open NumericalCertificates RealNode DefectFields Breakdown Breakdown.CertCell
open CellCalculus (ownSolid)
open ShiftEnclosure (vectorTensor)
open CellModelSplit (coordinateMatrix modelValues)
open private secantMap secantMap_basis from Translation.AdjointDefectFreeSecants
open private one from Translation.AppendBlock
open private dataMap from Certificate.AppendBlock
open private bound slack from Certificate.CellReductionModel
open TensorMap (pipeMaps_eval pairMaps_eval)
noncomputable section

abbrev ModelFields := [V3,V3,J3,J3]

def modelRead (s : Layout P n) (w : Tensor P) (K : Fin n) (σ : ℝ) (y : Space) : Tuple Tensor ModelFields :=
  CellModelSplit.modelEval s.model (CellReduction.read s.data w) (CellReduction.read s.walls w)
    K ProfileKey.azimuthOrder σ y

def marginValues (F : Space) (G : Space →L[ℝ] Space) (H : Tensor H3)
    (m : Tuple Tensor ModelFields) (e : ModelErrors) (u : Space) (ε : ℝ) : Tuple Tensor Values :=
  .cons (vectorTensor F) (.cons (coordinateMatrix G) (.cons H
    (m.append (.cons (CellBoxReplay.errorVector e) (.cons (vectorTensor u) (.cons (fun _ => ε) .nil))))))

private theorem secants_eval (s : Layout P n) (w : Tensor P) (σ : ℝ) (F : Space → Space) (y : Space)
    (h : ℝ) (field : ∀ x, s.velocity.eval (AdjointDefectEnclosure.fieldPoint w σ x) =
      .cons (vectorTensor (F x)) .nil) :
    (AdjointDefectEnclosure.fieldSecants s.velocity).eval (AdjointDefectEnclosure.secantQuery w σ y h) =
      .cons (coordinateMatrix (secantMap F y h)) .nil := by
  rw [AdjointDefectEnclosure.fieldSecants_tuple_eval s.velocity w σ F y h field]
  congr 1
  funext o
  exact (congrArg (fun x : Space => x (o 0)) (secantMap_basis F y h (o 1))).symm

set_option maxHeartbeats 750000 in
theorem marginsArgs_eval (s : Layout P n) (w : Tensor P) (K : Fin n) (ε σ : ℝ)
    (F : Space → Space) (y : Space) (h : ℝ) (u : Space) (H : Tensor H3)
    (field : ∀ x, s.velocity.eval (AdjointDefectEnclosure.fieldPoint w σ x) = .cons (vectorTensor (F x)) .nil)
    (hessian : s.hessian.eval (AdjointDefectEnclosure.fieldPoint w σ y) = .cons H .nil) :
    (marginsArgs s K).eval (modelEnv w ε σ y h u) =
      marginValues (F y) (secantMap F y h) H (modelRead s w K σ y)
        (InstanceModel.errors s.model (CellReduction.read s.data w) K) u ε := by
  simp only [marginsArgs, dataMap, pipeMaps_eval, pairMaps_eval, modelArgs_eval]
  change (s.velocity.eval (AdjointDefectEnclosure.fieldPoint w σ y)).append
    (((AdjointDefectEnclosure.fieldSecants s.velocity).eval (AdjointDefectEnclosure.secantQuery w σ y h)).append
      ((s.hessian.eval (AdjointDefectEnclosure.fieldPoint w σ y)).append
        ((modelRead s w K σ y).append (((CellBoxReplay.errorValues s.model K).eval
          (s.data.eval (.cons w .nil))).append (.cons (vectorTensor u)
            (Tuple.cons (F := Tensor) (a := R0) (fun _ => ε) .nil)))))) = _
  rw [field y, secants_eval s w σ F y h field, hessian, one (s.data.eval _), CellBoxReplay.errorValues_eval]
  rfl

private def error (e : ModelErrors) (i : Fin 4) : ℝ := ![e.velocity,e.vorticity,e.strain,e.vorticityGrad] i

private theorem bound_eval (F : Space) (G : Space →L[ℝ] Space) (H : Tensor H3) (m : Tuple Tensor ModelFields)
    (e : ModelErrors) (u : Space) (ε : ℝ) (i : Fin 4) :
    (bound i).eval (marginValues F G H m e u ε) = .cons (fun _ => error e i) .nil := by
  let env := marginValues F G H m e u ε
  let slot : Slot Values (Vec 5) := .next (.next (.next (.next (.next (.next (.next .here))))))
  change Tuple.cons (F := Tensor) (a := R0) ((ShiftEnclosure.readAt slot i.val).eval env) .nil = _
  congr 1
  funext o
  rw [ShiftEnclosure.readAt_eval, ShiftEnclosure.packedEntry,
    dite_eq_left (show 0 + i.val < 5 by have := i.isLt; omega)]
  have read : env.get slot = CellBoxReplay.errorVector e := by
    obtain ⟨a,b,c,d,rfl⟩ : ∃ a b c d, m = .cons a (.cons b (.cons c (.cons d .nil))) := by
      cases m with | cons a r => cases r with | cons b r => cases r with | cons c r =>
        cases r with | cons d r => cases r; exact ⟨a,b,c,d,rfl⟩
    rfl
  rw [read]
  fin_cases i <;> rfl

theorem velocityArgs_eval (D : CellLayerData k C e m) (K : Fin D.mesh.count) (σ : ℝ)
    (F : Space) (G : Space →L[ℝ] Space) (H : Tensor H3) (y u : Space) (ε : ℝ) :
    velocityArgs.eval (marginValues F G H (modelValues D σ y) (D.modelErrors K) u ε) =
      CellModelSplit.vectorInputs F (D.model.velocity.field D.mesh.box D.azimuthOrder σ y) (D.modelErrors K).velocity ε := by
  simp only [velocityArgs, pairMaps_eval, bound_eval]
  rfl

theorem vorticityArgs_eval (D : CellLayerData k C e m) (K : Fin D.mesh.count) (σ : ℝ)
    (F : Space) (G : Space →L[ℝ] Space) (H : Tensor H3) (y u : Space) (ε : ℝ) :
    vorticityArgs.eval (marginValues F G H (modelValues D σ y) (D.modelErrors K) u ε) =
      CellModelSplit.vorticityInputs G (D.model.vorticity.field D.mesh.box D.azimuthOrder σ y) (D.modelErrors K).vorticity ε := by
  simp only [vorticityArgs, pairMaps_eval, bound_eval]
  rfl

theorem strainArgs_eval (D : CellLayerData k C e m) (K : Fin D.mesh.count) (σ : ℝ)
    (F : Space) (G : Space →L[ℝ] Space) (H : Tensor H3) (y u : Space) (ε : ℝ) :
    strainArgs.eval (marginValues F G H (modelValues D σ y) (D.modelErrors K) u ε) =
      CellModelSplit.strainInputs G (D.model.strain.field D.mesh.box D.azimuthOrder σ y) u (D.modelErrors K).strain ε := by
  simp only [strainArgs, pairMaps_eval, bound_eval]
  rfl

theorem gradientArgs_eval (D : CellLayerData k C e m) (K : Fin D.mesh.count) (σ : ℝ)
    (F : Space) (G : Space →L[ℝ] Space) (H : Space →L[ℝ] Space →L[ℝ] Space) (y u : Space) (ε : ℝ) :
    gradientArgs.eval (marginValues F G (FarFieldVort.hessianTensor (hessian H))
      (modelValues D σ y) (D.modelErrors K) u ε) =
      CellModelSplit.vortGradientInputs H (D.model.vorticityGrad.field D.mesh.box D.azimuthOrder σ y)
        u (D.modelErrors K).vorticityGrad ε := by
  simp only [gradientArgs, pairMaps_eval, bound_eval]
  rfl

end
end AlpogeBuckmaster.Translation.CellReduction.Model
