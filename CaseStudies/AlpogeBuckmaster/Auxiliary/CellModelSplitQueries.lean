import Auxiliary.CellModelSplitChecks
import Auxiliary.CellModelSplitJet
import Translation.FarFieldVort
import Batteries.Tactic.OpenPrivate

namespace AlpogeBuckmaster.Translation.CellModelSplit
open NumericalCertificates RealNode DefectFields Breakdown
open ShiftEnclosure (vectorTensor)
open private scalarCoord from Auxiliary.DefectFields

noncomputable section

def vorticityInputs (G : Space →L[ℝ] Space) (model : Space) (b ε : ℝ) :
    Tuple Tensor [J3,V3,R0,R0] :=
  .cons (coordinateMatrix G) (.cons (vectorTensor model) (.cons (fun _ => b) (.cons (fun _ => ε) .nil)))

def strainInputs (G model : Space →L[ℝ] Space) (u : Space) (b ε : ℝ) :
    Tuple Tensor [J3,J3,V3,R0,R0] :=
  linearInputs G model u b ε

def vortGradientInputs (H : Space →L[ℝ] Space →L[ℝ] Space) (model : Space →L[ℝ] Space)
    (u : Space) (b ε : ℝ) : Tuple Tensor [H3,J3,V3,R0,R0] :=
  .cons (FarFieldVort.hessianTensor (hessian H)) (.cons (coordinateMatrix model)
    (.cons (vectorTensor u) (.cons (fun _ => b) (.cons (fun _ => ε) .nil))))

attribute [local irreducible] vectorError linearError curl strain FarFieldVort.vortGradient

theorem vorticityError_eval (G : Space →L[ℝ] Space) (model : Space) (b ε : ℝ) :
    vorticityError.eval (vorticityInputs G model b ε) =
      vectorError.eval (vectorInputs (curlVec G) model b ε) := by
  simp only [vorticityError, TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval]
  change vectorError.eval ((curl.eval (.cons (coordinateMatrix G) .nil)).append
    (.cons (vectorTensor model) (.cons (fun _ => b) (.cons (fun _ => ε) .nil)))) = _
  rw [curl_eval]
  rfl

theorem strainError_eval (G model : Space →L[ℝ] Space) (u : Space) (b ε : ℝ) :
    strainError.eval (strainInputs G model u b ε) =
      linearError.eval (linearInputs ((1/2:ℝ) • (G+G.adjoint)) model u b ε) := by
  simp only [strainError, TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval]
  change linearError.eval ((strain.eval (.cons (coordinateMatrix G) .nil)).append
    (.cons (coordinateMatrix model) (.cons (vectorTensor u) (.cons (fun _ => b)
      (.cons (fun _ => ε) .nil))))) = _
  rw [strain_eval]
  rfl

private theorem pairCoord_eta (u : Coord [3,3]) : pairCoord (u 0) (u 1) = u := by
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  exact Fin.cases rfl (fun q => Fin.elim0 q) j

private theorem vortGradient_tuple (H : Space →L[ℝ] Space →L[ℝ] Space) :
    FarFieldVort.vortGradient.eval (.cons (FarFieldVort.hessianTensor (hessian H)) .nil) =
      .cons (coordinateMatrix (CoerciveWeak.vortGradMap H)) .nil := by
  let t := FarFieldVort.vortGradient.eval (.cons (FarFieldVort.hessianTensor (hessian H)) .nil)
  have repr : t = .cons (t.get .here) .nil := by
    cases t with | cons a tail => cases tail; rfl
  change t = _
  rw [repr]
  apply congrArg (fun a : Tensor J3 => Tuple.cons a .nil)
  funext u
  nth_rw 1 [← pairCoord_eta u]
  exact FarFieldVort.vortGradient_eval H (u 0) (u 1)

theorem vortGradientError_eval (H : Space →L[ℝ] Space →L[ℝ] Space) (model : Space →L[ℝ] Space)
    (u : Space) (b ε : ℝ) :
    vortGradientError.eval (vortGradientInputs H model u b ε) =
      linearError.eval (linearInputs (CoerciveWeak.vortGradMap H) model u b ε) := by
  simp only [vortGradientError, TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval]
  change linearError.eval ((FarFieldVort.vortGradient.eval
    (.cons (FarFieldVort.hessianTensor (hessian H)) .nil)).append
    (.cons (coordinateMatrix model) (.cons (vectorTensor u) (.cons (fun _ => b)
      (.cons (fun _ => ε) .nil))))) = _
  rw [vortGradient_tuple]
  rfl

end
end AlpogeBuckmaster.Translation.CellModelSplit
