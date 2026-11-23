import Certificate.FarFieldStrain
import Auxiliary.FrozenEnclosureSamples
import Batteries.Tactic.OpenPrivate

namespace AlpogeBuckmaster.Translation.FarFieldStrain

open NumericalCertificates RealNode
open ShiftEnclosure (Space3 packedEntry vectorTensor displacement positions_eval referenceAt)
open private scalar origin from Auxiliary.ShiftSamples
open private query from Auxiliary.ShiftFields
open private reference_sample signedDifference_eval from Auxiliary.FrozenEnclosureSamples
open private referencePoints referenceSamples from Certificate.FarFieldStrain

noncomputable section

def secantInputs (bound ε : ℝ) (f g y yh : Space3) (len : ℝ) :
    Tuple Tensor [R0, R0, Vec 3, Vec 3, Vec 3, Vec 3, R0] :=
  .cons (scalar bound) (.cons (scalar ε) (.cons (vectorTensor f) (.cons (vectorTensor g)
    (.cons (vectorTensor y) (.cons (vectorTensor yh) (.cons (scalar len) .nil))))))

theorem secant_eval (bound ε : ℝ) (f g y yh : Space3) (len : ℝ) :
    secant.eval (secantInputs bound ε f g y yh len) =
      .cons (scalar (bound * len^2 - inner ℝ (g-f) (yh-y) + ε)) .nil := by
  let signed : Tensor R0 :=
    (FrozenEnclosure.signedDifference .here (.next .here) (.next (.next .here)) (.next (.next (.next .here)))).eval
      (.cons (vectorTensor f) (.cons (vectorTensor g) (.cons (vectorTensor y) (.cons (vectorTensor yh) .nil))))
  have hs (o : Coord []) : signed o = inner ℝ (g-f) (yh-y) :=
    signedDifference_eval _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl o
  let margin : Tensor R0 := fun _ => ∑ _ : Coord [], ∑ _ : Coord [], ∑ u : Coord [], ∑ _ : Coord [],
    (bound * len^2 - signed u + ε)
  have hm : margin = scalar (bound * len^2 - inner ℝ (g-f) (yh-y) + ε) := by
    funext o
    simp [margin, scalar, hs, Coord]
  rw [← hm]
  rfl

theorem positive_secant (bound ε : ℝ) (f g y yh : Space3) (len : ℝ)
    (pass : allPositive [[]] (secant.eval (secantInputs bound ε f g y yh len))) :
    0 < bound * len^2 - inner ℝ (g-f) (yh-y) + ε := by
  rw [secant_eval] at pass
  exact pass.1 origin

def referenceInputs (s : ShiftEnclosure.Layout) (w : Tensor (ShiftEnclosure.Data s))
    (bound ε σ : ℝ) (y seed : Space3) : Tuple Tensor (ReferenceInputs s) :=
  .cons w (.cons (scalar bound) (.cons (scalar ε) (.cons (scalar σ)
    (.cons (vectorTensor y) (.cons (vectorTensor seed) .nil)))))

attribute [local irreducible] ShiftEnclosure.referenceField ShiftEnclosure.referenceAt ShiftEnclosure.positions

private theorem referencePoints_eval (s : ShiftEnclosure.Layout) (w : Tensor (ShiftEnclosure.Data s))
    (bound ε σ : ℝ) (y seed : Space3) :
    let h := displacement (packedEntry w 0 (ShiftEnclosure.offStep s)) seed
    (referencePoints s).eval (referenceInputs s w bound ε σ y seed) =
      .cons w (.cons (scalar bound) (.cons (scalar ε) (.cons (scalar σ)
        (.cons (vectorTensor y) (.cons (vectorTensor (y+h)) (.cons (scalar ‖h‖) .nil)))))) := by
  intro h
  simp only [referencePoints, TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval]
  change (.cons w (.cons (scalar bound) (.cons (scalar ε) (.cons (scalar σ) .nil))) :
      Tuple Tensor [ShiftEnclosure.Data s, R0, R0, R0]).append
    ((ShiftEnclosure.positions s).eval (.cons w (.cons (scalar ε) (.cons ((fun _ => 0) : Tensor (Vec s.chart.parameters))
      (.cons (scalar σ) (.cons (vectorTensor y) (.cons (vectorTensor seed) .nil))))))) = _
  rw [positions_eval]
  rfl

theorem referenceSecants_eval (s : ShiftEnclosure.Layout) (w : Tensor (ShiftEnclosure.Data s))
    (bound ε σ : ℝ) (y seed : Space3) :
    let h := displacement (packedEntry w 0 (ShiftEnclosure.offStep s)) seed
    let f := referenceAt s w σ
    (referenceSecants s).eval (referenceInputs s w bound ε σ y seed) =
      secant.eval (secantInputs bound ε (f y) (f (y+h)) y (y+h) ‖h‖) := by
  intro h f
  simp only [referenceSecants, TensorMap.pipeMaps_eval, referencePoints_eval, referenceSamples,
    TensorMap.pairMaps_eval]
  change secant.eval ((.cons (scalar bound) (.cons (scalar ε) .nil) : Tuple Tensor [R0, R0]).append
    (((ShiftEnclosure.referenceField s).eval (query s w (fun _ => 0) σ y)).append
      (((ShiftEnclosure.referenceField s).eval (query s w (fun _ => 0) σ (y+h))).append
        (.cons (vectorTensor y) (.cons (vectorTensor (y+h)) (.cons (scalar ‖h‖) .nil)))))) = _
  rw [reference_sample, reference_sample]
  rfl

end
end AlpogeBuckmaster.Translation.FarFieldStrain
