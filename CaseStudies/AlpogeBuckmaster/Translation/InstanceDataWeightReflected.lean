import Certificate.InstanceDataWeightReflected
import Translation.InstanceDataReflection
import Auxiliary.InstanceDataWeightMirror
import Auxiliary.CellRows

namespace AlpogeBuckmaster.Translation.InstanceData
open NumericalCertificates ComplexNode Breakdown.CertCell Breakdown.CertCell.Instance WeightEnclosure
noncomputable section

private theorem checked_fold (rs : List (Region P T)) (r : Region P T) (w : Tensor P)
    (xs : Tuple Tensor T) (h : (rs.foldr Region.inter r).Mem w xs) :
    r.Mem w xs ∧ ∀ a ∈ rs, a.Mem w xs := by
  induction rs with
  | nil => exact ⟨h, by simp⟩
  | cons a rest ih =>
    obtain ⟨ha, ht⟩ := (Region.inter_mem _ _ _ _).mp h
    obtain ⟨hr, hs⟩ := ih ht
    exact ⟨hr, fun b hb => (List.mem_cons.mp hb).elim (fun e => e.symm ▸ ha) (hs b)⟩

def weightWitness (s : WeightEnclosure.Layout width c nE nM) (m : Mirrors c nE nM)
    (w : (reflectedWeightCertificate s m).witness) : (WeightEnclosure.certificate s).witness :=
  ⟨w.val, fun xs h => (checked_fold (mirrorChecks s m) _ _ _ (w.property xs h)).1⟩

private def reflectionWitness (s : WeightEnclosure.Layout width c nE nM) (m : Mirrors c nE nM)
    (w : (reflectedWeightCertificate s m).witness) : (reflectionCertificate s m).witness :=
  ⟨w.val, fun xs h => (checked_fold (mirrorChecks s m) _ _ _ (w.property xs h)).2 _
    (List.mem_cons_self)⟩

private theorem checked_mirror (s : WeightEnclosure.Layout width c nE nM) (m : Mirrors c nE nM)
    (w : (reflectedWeightCertificate s m).witness) (r : Region (CVec width) [R0])
    (h : r ∈ mirrorChecks s m) (ε : ℝ) (hε : 0 < ε) : r.Mem w.val (slack ε) := by
  have hp : (reflectedWeightCertificate s m).premise.Mem w.val (slack ε) := ⟨fun _ => hε,trivial⟩
  exact (checked_fold (mirrorChecks s m) _ _ _ (w.property _ hp)).2 r h

private theorem eta_eq (src dst : MuLayout width) (w : Tensor (CVec width))
    (h : ∀ ε, 0 < ε → (etaMirrorCheck src dst).Mem w (slack ε)) :
    readReal w dst.eta = readReal w src.eta := by
  let o : Coord [] := fun i => Fin.elim0 i
  let read (j : Fin width) (ε : ℝ) :=
    (CellRows.endpoint (.here : Slot [CVec width,R0] _) j).eval (.cons w (slack ε))
  have he (j : Fin width) (ε : ℝ) (u : Coord []) : read j ε u = readReal w j :=
    CellRows.endpoint_eval _ _ _ _
  by_contra ne
  have hpos : 0 < |readReal w src.eta - readReal w dst.eta| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm ne))
  let ε := |readReal w src.eta - readReal w dst.eta|
  have test := (h ε hpos).1 o
  change 0 < ∑ a : Coord [], ∑ b : Coord [], ∑ _ : Coord [],
    (ε - Real.sqrt ((read src.eta ε a - read dst.eta ε b)^2)) at test
  simp [Coord, he, Real.sqrt_sq_eq_abs, ε] at test

private theorem checked_eps (src dst : EpsLayout width) (w : Tensor (CVec width))
    (modes : dst.modes = src.modes.image flipLabel)
    (pass : ∀ a ∈ epsChecks src dst, ∀ ε, 0 < ε → a.Mem w (slack ε)) :
    decodeEps dst w = (decodeEps src w).mirror := by
  have wgt := InstanceDataWeightMirror.scalar_mirror src.weight dst.weight w 1
    (pass _ List.mem_cons_self)
  have step (a b : StepBlock width) (h : (a,b) ∈ src.steps.zip dst.steps) :
      decodeStep b w = (decodeStep a w).mirror :=
    InstanceDataWeightMirror.step_mirror a b w (pass _ (List.mem_cons_of_mem _
      (List.mem_map.mpr ⟨(a,b),h,rfl⟩)))
  have s1 := step src.share1 dst.share1 (by simp [EpsLayout.steps])
  have s2 := step src.share2 dst.share2 (by simp [EpsLayout.steps])
  have len := step src.len dst.len (by simp [EpsLayout.steps])
  have t0 := step src.t0 dst.t0 (by simp [EpsLayout.steps])
  have t1 := step src.t1 dst.t1 (by simp [EpsLayout.steps])
  have t2 := step src.t2 dst.t2 (by simp [EpsLayout.steps])
  have t3 := step src.t3 dst.t3 (by simp [EpsLayout.steps])
  have scale := step src.scale dst.scale (by simp [EpsLayout.steps])
  simp [decodeEps,EpsGiven.mirror,modes,Finset.coe_image,wgt,s1,s2,len,t0,t1,t2,t3,scale]

private theorem checked_mu (src dst : MuLayout width) (w : Tensor (CVec width))
    (modes : dst.modes = src.modes.image flipLabel)
    (pass : ∀ a ∈ muChecks src dst, ∀ ε, 0 < ε → a.Mem w (slack ε)) :
    decodeMu dst w = (decodeMu src w).mirror := by
  have wgt := InstanceDataWeightMirror.scalar_mirror src.weight dst.weight w 2
    (pass _ (by simp [muChecks]))
  have shr := InstanceDataWeightMirror.step_mirror src.share dst.share w (pass _ (by simp [muChecks]))
  have t4 := InstanceDataWeightMirror.step_mirror src.t4 dst.t4 w (pass _ (by simp [muChecks]))
  have eta := eta_eq src dst w (pass _ (by simp [muChecks]))
  simp [decodeMu,MuGiven.mirror,modes,Finset.coe_image,wgt,shr,t4,eta]

theorem reflectedWeights_of_witness (s : WeightEnclosure.Layout width c nE nM)
    (m : Mirrors c nE nM) (w : (reflectedWeightCertificate s m).witness) :
    IsFlipClosedValues (decodeWeights s w.val) m.eps m.mu := by
  have valid := mirrorsValid_of_witness s m (reflectionWitness s m w)
  have classes (i : Fin c) {r : Region (CVec width) [R0]} (h : r ∈ classChecks s m i) :
      r ∈ mirrorChecks s m := by
    simp only [mirrorChecks,List.mem_cons,List.mem_append]
    exact Or.inr (Or.inl (Or.inl (List.mem_flatMap.mpr ⟨i,List.mem_finRange i,h⟩)))
  constructor
  · intro ι
    change decodeScalar (s.strain (s.classOf (flipLabel ι))) 0 w.val =
      (decodeScalar (s.strain (s.classOf ι)) 0 w.val).mirror
    rw [classOf_flip s m valid]
    exact InstanceDataWeightMirror.scalar_mirror _ _ _ _
      (checked_mirror s m w _ (classes (s.classOf ι) (by simp [classChecks])))
  · intro ι
    change decodeScalar (s.vorticity (s.classOf (flipLabel ι))) 0 w.val =
      (decodeScalar (s.vorticity (s.classOf ι)) 0 w.val).mirror
    rw [classOf_flip s m valid]
    exact InstanceDataWeightMirror.scalar_mirror _ _ _ _
      (checked_mirror s m w _ (classes (s.classOf ι) (by simp [classChecks])))
  · intro i
    refine checked_eps _ _ _ (valid.2.2.1 i) (fun r h => checked_mirror s m w r ?_)
    simp only [mirrorChecks,List.mem_cons,List.mem_append]
    exact Or.inr (Or.inl (Or.inr (List.mem_flatMap.mpr ⟨i,List.mem_finRange i,h⟩)))
  · intro i
    refine checked_mu _ _ _ (valid.2.2.2 i) (fun r h => checked_mirror s m w r ?_)
    simp only [mirrorChecks,List.mem_cons,List.mem_append]
    exact Or.inr (Or.inr (List.mem_flatMap.mpr ⟨i,List.mem_finRange i,h⟩))

end
end AlpogeBuckmaster.Translation.InstanceData
