import Translation.BasePhase
import Auxiliary.MemberData

namespace AlpogeBuckmaster.Translation.ProfileField
open NumericalCertificates RealNode ShiftEnclosure
noncomputable section

/-- A representative reads every in-header coefficient from the original field, including
the logarithmic phase parameters and the entire rate vector. -/
theorem memberHeader (c : Chart) (pre : List Member) (r : Member) (post : List Member)
    (w : Tensor (Data c (pre++r::post))) (offset i : ℕ) (hi : offset+i < header c) :
    packedEntry (memberData c pre r post w) offset i = packedEntry w offset i := by
  have size := localSize_eq c r
  have hn : offset+i < r.localSize c := by omega
  have hw : offset+i < common c + ((pre++r::post).map Member.width).sum := by
    change offset+i < header c + (c.originDegree+2) + _
    omega
  simp only [packedEntry,dite_eq_left hn,dite_eq_left hw]
  exact gather_entry c r (common c+(pre.map Member.width).sum) (.here : Slot [Data c (pre++r::post)] _) (.cons w .nil)
    ⟨_,hn⟩ ⟨_,hw⟩ (ite_eq_left hi)

private abbrev stepWidth (c : Chart) := (StepPhase.Data c.stepCells c.stepDegree).shape.head!

/-- At a nonaxis representative the phase and its scaled derivative use the field's
decoded radial phase. The moving-phase rate pairs the query with the same field header. -/
theorem nonaxis_phase (c : Chart) (pre post : List Member) (g : ProfileKey.MeshLayout)
    (k : ProfileKey.Key) (hm : k.azimuth ≠ 0) (hr : 2 ≤ g.radialT.order) (hp : 2 ≤ g.polarX.order)
    (w : (certificate c (pre++Member.nonaxis g k hm hr hp::post)).witness)
    (t x : Tensor R0) (y : Tensor (Vec 3)) (r : Tensor R0) (s : ℝ) (hs : 0 ≤ s)
    (q : Tensor (Vec c.parameters)) (σ : Tensor R0) (o : Coord []) :
    let rep := Member.nonaxis g k hm hr hp
    let members := pre++rep::post
    let phase := decodedBasePhase c members w.val
    let v := memberData c pre rep post w.val
    let env : Tuple Tensor (ProfileKey.Prepared (layout c g)) := .cons v (.cons t (.cons x
      (.cons y (.cons r (.cons (fun _ => s) (.cons q (.cons σ .nil)))))))
    let out := (ProfileKey.basePhase (layout c g) k).eval env
    out.get .here o = phase s ∧ out.get (.next .here) o = 2*s*deriv phase s ∧
      out.get (.next (.next .here)) o = Breakdown.CellReduction.Instantiation.phaseRate
        (fun i => packedEntry w.val (stepWidth c+2) i.val) (fun i => q (vecCoord i)) := by
  intro rep members phase v env out
  have head := memberHeader c pre rep post w.val
  have amp : packedEntry v 0 (stepWidth c) = packedEntry w.val 0 (stepWidth c) :=
    head _ _ (by change 0+stepWidth c < stepWidth c+2+c.parameters; omega)
  have den : packedEntry v 0 (stepWidth c+1) = packedEntry w.val 0 (stepWidth c+1) :=
    head _ _ (by change 0+(stepWidth c+1) < stepWidth c+2+c.parameters; omega)
  have ab := ProfileKey.basePhase_outputs (layout c g) k v t x y r s q σ o
  change out.get .here o = logPhase (packedEntry v 0 (stepWidth c)) (packedEntry v 0 (stepWidth c+1)) s ∧ out.get (.next .here) o =
    2*packedEntry v 0 (stepWidth c)*s/(packedEntry v 0 (stepWidth c+1)+s) at ab
  rw [amp,den] at ab
  refine ⟨ab.1,ab.2.trans (logPhase_scaledSlope _ (denominator_pos c members w) hs),?_⟩
  have rate := ProfileKey.basePhase_rate (layout c g) k v t x y r (fun _ => s) q σ o
  change out.get (.next (.next .here)) o = Breakdown.CellReduction.Instantiation.phaseRate
    (fun i => packedEntry v (stepWidth c+2) i.val) (fun i => q (vecCoord i)) at rate
  rw [rate]
  congr 1
  funext i
  apply head
  change stepWidth c+2+i.val < stepWidth c+2+c.parameters
  omega

end
end AlpogeBuckmaster.Translation.ProfileField
