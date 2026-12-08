import Certificate.InstanceDataWeightTables
import Translation.InstanceDataWeightReflected
import Translation.InstanceDataFrames
import Translation.WeightEnclosureFlipFamilies
import Translation.InstanceData

namespace AlpogeBuckmaster.Translation.InstanceData
open NumericalCertificates ComplexNode Breakdown Breakdown.CertCell WeightEnclosure
noncomputable section

/-- Fill the paper instance from the checked weight vector and the row and
actuator catalogs of the candidate. -/
def tableInstance (s : WeightTableLayout width c k nE nM) (w : Tensor (CVec width))
    (cap : ℝ) (modes : Fin k → Finset (ℤ × ℤ)) (jmax : ℕ) :
    Instance.InstanceData k (Fin c) nE nM where
  weights := decodeWeights s.weights w
  epsFrame := frameAt s.epsFrame w
  muFrame := frameAt s.muFrame w
  epsSpeed β := (decodeChartBound (s.bounds.epsSpeed β) w).eval (decodeWeights s.weights w).chart
  muSpeed β := (decodeChartBound (s.bounds.muSpeed β) w).eval (decodeWeights s.weights w).chart
  epsMirror := s.flips.epsMirror
  muMirror := s.flips.muMirror
  rowWeightMax := cap
  actuatorModes := modes
  actuatorRange := jmax

def shapeWitness (s : WeightTableLayout width c k nE nM)
    (w : (weightTableCertificate s).witness) :
    (reflectedWeightCertificate s.weights s.mirrors).witness :=
  ⟨w.val,fun xs h => by
    have pass := w.property xs h
    simp only [weightTableCertificate,Region.inter_mem] at pass
    exact pass.1⟩

private def speedWitness (s : WeightTableLayout width c k nE nM)
    (w : (weightTableCertificate s).witness) :
    (flipCertificate s.bounds s.flips).witness :=
  ⟨w.val,fun xs h => by
    have pass := w.property xs h
    simp only [weightTableCertificate,Region.inter_mem] at pass
    exact pass.2.1⟩

private def epsFrameWitness (s : WeightTableLayout width c k nE nM)
    (w : (weightTableCertificate s).witness) :
    (frameCertificate s.epsFrame s.flips.epsMirror).witness :=
  ⟨w.val,fun xs h => by
    have pass := w.property xs h
    simp only [weightTableCertificate,Region.inter_mem] at pass
    exact pass.2.2.1⟩

private def muFrameWitness (s : WeightTableLayout width c k nE nM)
    (w : (weightTableCertificate s).witness) :
    (frameCertificate s.muFrame s.flips.muMirror).witness :=
  ⟨w.val,fun xs h => by
    have pass := w.property xs h
    simp only [weightTableCertificate,Region.inter_mem] at pass
    exact pass.2.2.2.1⟩

theorem weightCoercivity (s : WeightTableLayout width c k nE nM)
    (w : (weightTableCertificate s).witness) : (decodeWeights s.weights w.val).c = 3/50 := by
  let a := readReal w.val s.weights.coercivity
  change a = 3 / 50
  by_contra bad
  let ε := |a-3/50|
  let xs := slack ε
  have pre : (weightTableCertificate s).premise.Mem w.val xs := by
    exact ⟨fun _ => abs_pos.mpr (sub_ne_zero.mpr bad),trivial⟩
  have pass := w.property xs pre
  simp only [weightTableCertificate,Region.inter_mem] at pass
  let o : Coord [] := fun i => Fin.elim0 i
  let read := (CellRows.endpoint (.here : Slot [CVec width,R0] _) s.weights.coercivity).eval (.cons w.val xs)
  have h := pass.2.2.2.2.1 o
  change 0 < ∑ u : Coord [], ∑ _ : Coord [], (ε - Real.sqrt ((read u-3/50)^2)) at h
  have entry (u : Coord []) : read u = a := CellRows.endpoint_eval _ _ _ _
  simp [Coord, entry, ε, Real.sqrt_sq_eq_abs] at h

theorem tableReflections (s : WeightTableLayout width c k nE nM)
    (w : (weightTableCertificate s).witness) (cap : ℝ) (modes : Fin k → Finset (ℤ × ℤ))
    (jmax : ℕ) :
    let x := tableInstance s w.val cap modes jmax
    Instance.IsFlipClosedValues x.weights x.epsMirror x.muMirror ∧
      (∀ q β, x.epsFrame q (x.epsMirror β) = -x.epsFrame q β) ∧
      (∀ q β, x.muFrame q (x.muMirror β) = -x.muFrame q β) ∧
      (∀ β y, x.epsSpeed (x.epsMirror β) (flipPoint y) = x.epsSpeed β y) ∧
      (∀ β y, x.muSpeed (x.muMirror β) (flipPoint y) = x.muSpeed β y) := by
  intro x
  have speed := speed_flip_of_witness s.bounds s.flips (speedWitness s w) x.weights.chart
  exact ⟨reflectedWeights_of_witness s.weights s.mirrors (shapeWitness s w),
    frame_flip s.epsFrame s.flips.epsMirror (epsFrameWitness s w),
    frame_flip s.muFrame s.flips.muMirror (muFrameWitness s w), speed⟩

theorem weightInstance_of_tables (s : WeightTableLayout width c k nE nM)
    (w : (weightTableCertificate s).witness) (cap : ℝ) (modes : Fin k → Finset (ℤ × ℤ))
    (jmax : ℕ) (D : CellLayerData k (Fin c) nE nM) (coercivity : D.coercivity = 3/50)
    (values : Instance.IsWeightValues (decodeWeights s.weights w.val)) :
    let x := tableInstance s w.val cap modes jmax
    Instance.IsWeightInstance (install D x) x.weights x.epsFrame x.muFrame x.epsSpeed x.muSpeed
      x.epsMirror x.muMirror := by
  intro x
  obtain ⟨flip,ef,mf,es,ms⟩ := tableReflections s w cap modes jmax
  exact isWeightInstance D x values flip ((weightCoercivity s w).trans coercivity.symm) ef mf es ms

end
end AlpogeBuckmaster.Translation.InstanceData
