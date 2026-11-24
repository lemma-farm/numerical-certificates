import Certificate.AdjointDefectSecantBundle
import Translation.AdjointDefectEnergyBundle
import Translation.AdjointDefectDualLimit

namespace AlpogeBuckmaster.Translation.AdjointDefectEnclosure

open NumericalCertificates RealNode
open private fold_mem from Translation.AdjointDefectEnergyBundle
open private sumPositions lookup from NumericalCertificates.Real
open private withInputs inputRefs liftRefs withBound withVars scalarSlot from NumericalCertificates.DSL

noncomputable section

set_option maxHeartbeats 800000

private theorem secantBundlePremise (layouts : List (EnergyLayout P m k)) (b : BudgetLayout P k) (j : Fin k)
    (secants : List (EnergyLayout P m k × TensorMap (ParameterSecantQuery P k) [Vec 3]))
    (w : Tensor P) (ε : ℝ) (xs : Tuple Tensor [Vec k,R0,Vec 3]) (h : ℝ)
    (hε : 0 < ε) (hh : h ∈ Set.Ioo (0 : ℝ) 1) :
    (secantBundle layouts b j secants).premise.Mem w
      ((.cons (fun _ => ε) xs : Tuple Tensor (Tests k)).append (.cons (fun _ => h) .nil)) := by
  cases xs with | cons q xs =>
  cases xs with | cons σ xs =>
  cases xs with | cons y xs =>
  cases xs
  have gap (o : Coord []) : (∑ _ : Coord [], (1-h)) = 1-h := by simp [Coord]
  change (∀ o : Coord [], 0 < ε) ∧ (∀ o : Coord [], 0 < h) ∧
    (∀ o : Coord [], 0 < ∑ _ : Coord [], (1-h)) ∧ True
  exact ⟨fun _ => hε, fun _ => hh.1, fun o => (gap o).symm ▸ sub_pos.mpr hh.2, trivial⟩

/-- Drop the displacement query by evaluating the common certificate at an
interior positive step. -/
def bundleEnergyWitness (layouts : List (EnergyLayout P m k)) (b : BudgetLayout P k) (j : Fin k)
    (secants : List (EnergyLayout P m k × TensorMap (ParameterSecantQuery P k) [Vec 3]))
    (w : (secantBundle layouts b j secants).witness) : (energyBundle layouts b j).witness := by
  refine ⟨w.val, ?_⟩
  intro xs h
  cases xs with | cons e xs =>
  let ε := e (fun i => Fin.elim0 i)
  have eq : e = fun _ => ε := by
    funext u
    have hu : u = (fun i => Fin.elim0 i) := funext fun i => Fin.elim0 i
    exact congrArg e hu
  have hε : 0 < ε := h.1 (fun i => Fin.elim0 i)
  rw [eq]
  let qs : Tuple Tensor (FullTests k) :=
    (.cons (fun _ => ε) xs : Tuple Tensor (Tests k)).append (.cons (fun _ => 1/2) .nil)
  have pass := w.property qs (secantBundlePremise layouts b j secants w.val ε xs (1/2) hε (by norm_num))
  let r := (energyBundle layouts b j).conclusion
  let rr : Region P (FullTests k) := ⟨r.shapes, (radialProjection P k).pipeMaps r.residuals⟩
  have radial := fold_mem _ _ _ _ pass rr List.mem_cons_self
  have project : (radialProjection P k).eval (.cons w.val qs) = .cons w.val (.cons (fun _ => ε) xs) := by
    cases xs with | cons q xs =>
    cases xs with | cons t xs =>
    cases xs with | cons y xs =>
    cases xs
    rfl
  unfold rr Region.Mem at radial
  rw [TensorMap.pipeMaps_eval, project] at radial
  exact radial

theorem pass_from_secantBundle (layouts : List (EnergyLayout P m k)) (b : BudgetLayout P k) (j : Fin k)
    (secants : List (EnergyLayout P m k × TensorMap (ParameterSecantQuery P k) [Vec 3]))
    (w : (secantBundle layouts b j secants).witness)
    (layout : EnergyLayout P m k) (f : TensorMap (ParameterSecantQuery P k) [Vec 3])
    (hf : (layout,f) ∈ secants) :
    ∀ q σ y, ∀ h ∈ Set.Ioo (0 : ℝ) 1, ∀ ε > 0,
      0 < ((radialSecantMargin layout f).eval (radialSecantTestArgs w.val q σ y h ε)).get
        .here (fun i => Fin.elim0 i) := by
  intro q σ y h hh ε hε
  let tail : Tuple Tensor [Vec k,R0,Vec 3] := .cons (fun u => q (u 0)) (.cons (fun _ => σ)
    (.cons (ShiftEnclosure.vectorTensor y) .nil))
  let xs : Tuple Tensor (FullTests k) := (.cons (fun _ => ε) tail : Tuple Tensor (Tests k)).append
    (.cons (fun _ => h) .nil)
  have pass := w.property xs (secantBundlePremise layouts b j secants w.val ε tail h hε hh)
  have tested := fold_mem _ _ _ _ pass (secantCheck layout f) (List.mem_cons_of_mem _
    (List.mem_map.mpr ⟨(layout,f),hf,rfl⟩))
  unfold secantCheck Region.Mem at tested
  rw [TensorMap.pipeMaps_eval] at tested
  have project : (secantProjection P k).eval (.cons w.val xs) =
      radialSecantTestArgs w.val q σ y h ε := rfl
  rw [project] at tested
  have positive : allPositive [[]] ((radialSecantMargin layout f).eval
      (radialSecantTestArgs w.val q σ y h ε)) := tested
  generalize (radialSecantMargin layout f).eval (radialSecantTestArgs w.val q σ y h ε) = out at positive ⊢
  cases out with | cons value rest =>
  cases rest
  exact positive.1 _

end
end AlpogeBuckmaster.Translation.AdjointDefectEnclosure
