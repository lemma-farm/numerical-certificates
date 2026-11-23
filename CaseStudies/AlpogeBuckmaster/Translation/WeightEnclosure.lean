import Certificate.WeightEnclosure
import Translation.JoinedScalar
import Auxiliary.CellRows

namespace AlpogeBuckmaster.Translation.WeightEnclosure
open NumericalCertificates RealNode ComplexNode Splines
open Breakdown.CellCert.GivenFields Breakdown.CertCell.Instance
open TensorMap (pipeMaps pipeMaps_eval)
noncomputable section

def readReal (w : Tensor (CVec width)) (j : Fin width) : ℝ := (w (vecCoord j)).re

def scalarData (s : ScalarBlock width) (w : Tensor (CVec width)) : Tensor s.Data :=
  ((scalarArgs s).eval (.cons w (.cons (fun _ => 0) .nil))).get .here

def decodeScalar (s : ScalarBlock width) (d : ℕ) (w : Tensor (CVec width)) : ChartScalar :=
  JoinedScalar.decode d (scalarData s w)

def stepData (s : StepBlock width) (w : Tensor (CVec width)) : Tuple Tensor s.Tables :=
  let r := (stepArgs s).eval (.cons w (.cons (fun _ => 0) .nil))
  .cons (r.get .here) (.cons (r.get (.next .here)) (.cons (r.get (.next (.next .here)))
    (.cons (r.get (.next (.next (.next .here)))) .nil)))

private def matrixEntry (u : Tensor (Mat nt nx)) (i j : ℕ) : ℝ :=
  if hi : i < nt then if hj : j < nx then u (pairCoord ⟨i,hi⟩ ⟨j,hj⟩) else 0 else 0

def decodeStep (s : StepBlock width) (w : Tensor (CVec width)) : StepDatum :=
  let t := stepData s w
  ⟨⟨List.ofFn (t.get .here ∘ vecCoord), List.ofFn (t.get (.next .here) ∘ vecCoord)⟩,
    matrixEntry (t.get (.next (.next .here))), matrixEntry (t.get (.next (.next (.next .here)))), s.decay⟩

def decodeEps (s : EpsLayout width) (w : Tensor (CVec width)) : EpsGiven where
  modes := s.modes
  weight := decodeScalar s.weight 1 w
  share1 := decodeStep s.share1 w
  share2 := decodeStep s.share2 w
  len := decodeStep s.len w
  t0 := decodeStep s.t0 w
  t1 := decodeStep s.t1 w
  t2 := decodeStep s.t2 w
  t3 := decodeStep s.t3 w
  scale := decodeStep s.scale w

def decodeMu (s : MuLayout width) (w : Tensor (CVec width)) : MuGiven where
  modes := s.modes
  weight := decodeScalar s.weight 2 w
  share := decodeStep s.share w
  t4 := decodeStep s.t4 w
  eta := readReal w s.eta

/-- Every piece uses the decoded chart and the same coercivity constants. -/
def decodeWeights (s : Layout width c e m) (w : Tensor (CVec width)) : WeightValues (Fin c) e m where
  chart := ⟨readReal w s.length,readReal w s.coreRadius,readReal w s.chartEps,s.azimuthOrder⟩
  centralRadius := readReal w s.centralRadius
  classOf := s.classOf
  strainWeight i := decodeScalar (s.strain i) 0 w
  vorticityWeight i := decodeScalar (s.vorticity i) 0 w
  eps i := decodeEps (s.eps i) w
  mu i := decodeMu (s.mu i) w
  c := readReal w s.coercivity
  cμ := readReal w s.cMu

@[simp] theorem decodeWeights_eps_modes (s : Layout width c e m) (w : Tensor (CVec width)) (i : Fin e) :
    ((decodeWeights s w).eps i).modes = ↑(s.eps i).modes := rfl

@[simp] theorem decodeWeights_mu_modes (s : Layout width c e m) (w : Tensor (CVec width)) (i : Fin m) :
    ((decodeWeights s w).mu i).modes = ↑(s.mu i).modes := rfl

private theorem labelRepresentative_neg (i : Label) : labelRepresentative (-i) = labelRepresentative i := by
  obtain ⟨a,b⟩ := i
  change (if -a < 0 ∨ (-a = 0 ∧ -b < 0) then (-(-a),-(-b)) else (-a,-b)) =
    (if a < 0 ∨ (a = 0 ∧ b < 0) then (-a,-b) else (a,b))
  rcases lt_trichotomy a 0 with ha|rfl|ha
  · simp [ha, ha.ne, ha.not_gt]
  · rcases lt_trichotomy b 0 with hb|rfl|hb
    · simp [hb, hb.not_gt]
    · simp
    · simp [hb, hb.not_gt]
  · simp [ha, ha.ne', ha.not_gt]

theorem classOf_neg (s : Layout width c e m) (i : Label) : s.classOf (-i) = s.classOf i := by
  rw [Layout.classOf, labelRepresentative_neg]
  rfl

def slack (ε : ℝ) : Tuple Tensor Tests := .cons (fun _ => ε) .nil

attribute [local irreducible] Region.Mem

private theorem fold_pass (rs : List (Region P T)) (last : Region P T) (w : Tensor P) (x : Tuple Tensor T)
    (h : (rs.foldr Region.inter last).Mem w x) : ∀ r ∈ rs, r.Mem w x := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    obtain ⟨hr,hs⟩ := (Region.inter_mem _ _ _ _).mp h
    intro a ha
    rcases List.mem_cons.mp ha with rfl|ht
    · exact hr
    · exact ih hs a ht

theorem checked (s : Layout width c e m) (w : (certificate s).witness)
    (r : Region (CVec width) Tests) (hr : r ∈ s.checks) (ε : ℝ) (he : 0 < ε) :
    r.Mem w.val (slack ε) := by
  have h : (certificate s).premise.Mem w.val (slack ε) := by
    unfold Region.Mem certificate
    exact ⟨fun _ => he,trivial⟩
  have pass := w.property (slack ε) h
  unfold certificate at pass
  exact fold_pass s.checks _ _ _ pass r hr

theorem scalarArgs_eval (s : ScalarBlock width) (w : Tensor (CVec width)) (ε : Tensor R0) :
    (scalarArgs s).eval (.cons w (.cons ε .nil)) = .cons (scalarData s w) (.cons ε .nil) := rfl

private theorem scalarCheck_mem (s : ScalarBlock width) (w : Tensor (CVec width)) (a : ℕ)
    (ε : Tensor R0) (h : (scalarCheck s a).Mem w (.cons ε .nil)) :
    (s.certificate a).conclusion.Mem (scalarData s w) (.cons ε .nil) := by
  unfold Region.Mem at h ⊢
  change allPositive _ ((pipeMaps (scalarArgs s) (s.certificate a).conclusion.residuals).eval _) at h
  rwa [pipeMaps_eval, scalarArgs_eval] at h

def scalarWitness (s : ScalarBlock width) (w : Tensor (CVec width)) (a : ℕ)
    (pass : ∀ ε, 0 < ε → (scalarCheck s a).Mem w (slack ε)) : (s.certificate a).witness := by
  refine ⟨scalarData s w, ?_⟩
  intro xs hp
  cases xs with | cons ε xs =>
  cases xs
  let o : Coord [] := fun j => Fin.elim0 j
  have constant : ε = fun _ => ε o := by
    funext u
    have eq : u = o := by funext j; exact Fin.elim0 j
    rw [eq]
  unfold Region.Mem at hp
  have h : 0 < ε o := hp.1 o
  rw [constant]
  exact scalarCheck_mem s w a (fun _ => ε o) (pass (ε o) h)

theorem scalar_joined (s : ScalarBlock width) (w : Tensor (CVec width)) (d a : ℕ)
    (pass : ∀ ε, 0 < ε → (scalarCheck s a).Mem w (slack ε)) :
    IsJoinedScalar a (decodeScalar s d w) :=
  JoinedScalar.isJoinedScalar d (scalarWitness s w a pass)

theorem stepArgs_eval (s : StepBlock width) (w : Tensor (CVec width)) (ε : Tensor R0) :
    let b := stepData s w
    (stepArgs s).eval (.cons w (.cons ε .nil)) =
      .cons (b.get .here) (.cons (b.get (.next .here)) (.cons (b.get (.next (.next .here)))
        (.cons (b.get (.next (.next (.next .here)))) (.cons ε .nil)))) := rfl

attribute [local irreducible] meshAxis stepArgs stepData

theorem step_positive (s : StepBlock width) (w : Tensor (CVec width))
    (pass : ∀ ε, 0 < ε → (stepCheck s).Mem w (slack ε)) :
    IsPositiveStep (decodeStep s w) := by
  let tables := stepData s w
  have all (ε : ℝ) (he : 0 < ε) := pass ε he
  simp only [stepCheck, Region.inter_mem] at all
  have ht : MeshPass (tables.get .here) := by
    intro ε he
    have h := (all ε he).1
    unfold Region.Mem at h
    change allPositive [[s.radial],[],[]] ((pipeMaps
      (pipeMaps (stepArgs s) (tensorMap [t,_x,_u,_l,z] => yieldTensors [t,z]))
      (meshAxis s.radial)).eval (.cons w (.cons (fun _ => ε) .nil))) at h
    simp only [pipeMaps_eval, stepArgs_eval] at h
    change allPositive [[s.radial],[],[]] ((meshAxis s.radial).eval
      (.cons (tables.get .here) (.cons (fun _ => ε) .nil)))
    exact h
  have hx : MeshPass (tables.get (.next .here)) := by
    intro ε he
    have h := (all ε he).2.1
    unfold Region.Mem at h
    change allPositive [[s.transverse],[],[]] ((pipeMaps
      (pipeMaps (stepArgs s) (tensorMap [_t,x,_u,_l,z] => yieldTensors [x,z]))
      (meshAxis s.transverse)).eval (.cons w (.cons (fun _ => ε) .nil))) at h
    simp only [pipeMaps_eval, stepArgs_eval] at h
    change allPositive [[s.transverse],[],[]] ((meshAxis s.transverse).eval
      (.cons (tables.get (.next .here)) (.cons (fun _ => ε) .nil)))
    exact h
  obtain ⟨ts,tf,tl⟩ := meshAxis_list (tables.get .here) ht
  obtain ⟨xs,xf,xl⟩ := meshAxis_list (tables.get (.next .here)) hx
  refine ⟨⟨ts,xs,tf,tl,xf,xl⟩, ?_⟩
  have h := (all 1 zero_lt_one).2.2
  unfold Region.Mem at h
  change allPositive [[s.radial,s.transverse],[s.radial,s.transverse]] ((pipeMaps
    (stepArgs s) (tensorMap [_t,_x,u,l,_z] => yieldTensors [u,l])).eval
    (.cons w (.cons (fun _ => 1) .nil))) at h
  rw [pipeMaps_eval, stepArgs_eval] at h
  intro i j hi hj
  have hi' : i < s.radial := by
    change i < cellCount (List.ofFn (tables.get .here ∘ vecCoord)) at hi
    rwa [cellCount_ofFn (n := s.radial) (tables.get .here)] at hi
  have hj' : j < s.transverse := by
    change j < cellCount (List.ofFn (tables.get (.next .here) ∘ vecCoord)) at hj
    rwa [cellCount_ofFn (n := s.transverse) (tables.get (.next .here))] at hj
  let u := pairCoord (⟨i,hi'⟩ : Fin s.radial) (⟨j,hj'⟩ : Fin s.transverse)
  have h' : 0 < tables.get (.next (.next .here)) u ∧
      0 < tables.get (.next (.next (.next .here))) u := ⟨h.1 u,h.2.1 u⟩
  simpa only [decodeStep, matrixEntry, hi',hj',dite_true] using h'

private def origin : Coord [] := fun i => Fin.elim0 i

theorem chart_bounds (s : Layout width c e m) (w : (certificate s).witness) :
    let W := decodeWeights s w.val
    IsChartParams W.chart ∧ 0 < W.centralRadius ∧ 0 < W.c ∧ W.c < 1 ∧ 0 < W.cμ ∧ W.cμ < 1 := by
  have h := checked s w (chartCheck s) (List.mem_cons_self) 1 zero_lt_one
  unfold Region.Mem at h
  let entry (j : Fin width) := (CellRows.endpoint (.here : Slot [CVec width,R0] _) j).eval
    (.cons w.val (slack 1))
  have read (j : Fin width) (u : Coord []) : entry j u = readReal w.val j :=
    CellRows.endpoint_eval _ _ _ _
  have cap : readReal w.val s.chartEps < 1/8 := by
    have p := h.2.2.2.1 origin
    change 0 < ∑ u : Coord [], (1/8-entry s.chartEps u) at p
    exact sub_pos.mp (by simpa [read, Coord] using p)
  have azi : 0 < s.azimuthOrder := by
    have p := h.2.2.2.2.1 origin
    change 0 < ((s.azimuthOrder : ℤ) : ℝ) at p
    exact_mod_cast p
  have cOne : readReal w.val s.coercivity < 1 := by
    have p := h.2.2.2.2.2.2.2.1 origin
    change 0 < ∑ u : Coord [], (1-entry s.coercivity u) at p
    exact sub_pos.mp (by simpa [read, Coord] using p)
  have muOne : readReal w.val s.cMu < 1 := by
    have p := h.2.2.2.2.2.2.2.2.2.1 origin
    change 0 < ∑ u : Coord [], (1-entry s.cMu u) at p
    exact sub_pos.mp (by simpa [read, Coord] using p)
  exact ⟨⟨(h.1 origin).trans_eq (read s.length origin),(h.2.1 origin).trans_eq (read s.coreRadius origin),
    (h.2.2.1 origin).trans_eq (read s.chartEps origin),cap,azi⟩,
    (h.2.2.2.2.2.1 origin).trans_eq (read s.centralRadius origin),
    (h.2.2.2.2.2.2.1 origin).trans_eq (read s.coercivity origin),
    cOne,(h.2.2.2.2.2.2.2.2.1 origin).trans_eq (read s.cMu origin),muOne⟩

theorem classCheck_mem (s : Layout width c e m) (i : Fin c)
    (r : Region (CVec width) Tests)
    (hr : r ∈ [scalarCheck (s.strain i) 2,scalarCheck (s.vorticity i) 2]) : r ∈ s.checks := by
  unfold Layout.checks
  rw [List.append_assoc]
  exact List.mem_cons_of_mem _ (List.mem_append_left _
    (List.mem_flatMap.mpr ⟨i,List.mem_finRange i,hr⟩))

theorem epsCheck_mem (s : Layout width c e m) (i : Fin e)
    (r : Region (CVec width) Tests)
    (hr : r ∈ scalarCheck (s.eps i).weight 0 :: (s.eps i).steps.map stepCheck) : r ∈ s.checks := by
  unfold Layout.checks
  rw [List.append_assoc]
  exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_left _
    (List.mem_flatMap.mpr ⟨i,List.mem_finRange i,hr⟩)))

theorem muCheck_mem (s : Layout width c e m) (i : Fin m)
    (r : Region (CVec width) Tests)
    (hr : r ∈ [scalarCheck (s.mu i).weight 0,etaCheck (s.mu i),
      stepCheck (s.mu i).share,stepCheck (s.mu i).t4]) : r ∈ s.checks := by
  unfold Layout.checks
  rw [List.append_assoc]
  exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨i,List.mem_finRange i,hr⟩)))

/-- The shared finite tables supply the joins, chart parameters and positive step
data. Core, origin and sign checks use the same decoded scalar tables. -/
theorem isWeightValues_of_shapeChecks (s : Layout width c e m) (w : (certificate s).witness)
    (strainCore : ∀ i, IsConstantCore (decodeWeights s w.val).centralRadius
      ((decodeWeights s w.val).strainWeight i))
    (vorticityCore : ∀ i, IsConstantCore (decodeWeights s w.val).centralRadius
      ((decodeWeights s w.val).vorticityWeight i))
    (epsFlat : ∀ i, IsFlatAtOrigin ((decodeWeights s w.val).eps i).weight)
    (muFlat : ∀ i, IsFlatAtOrigin ((decodeWeights s w.val).mu i).weight)
    (strainNonneg : ∀ i, HasNonnegValues ((decodeWeights s w.val).strainWeight i))
    (epsNonneg : ∀ i, HasNonnegValues ((decodeWeights s w.val).eps i).weight)
    (muNonneg : ∀ i, HasNonnegValues ((decodeWeights s w.val).mu i).weight) :
    IsWeightValues (decodeWeights s w.val) := by
  obtain ⟨chart,_,cPos,cOne,muPos,muOne⟩ := chart_bounds s w
  refine {
    classes_finite := inferInstance
    chart_valid := chart
    c_pos := cPos
    c_lt_one := cOne
    cμ_pos := muPos
    cμ_lt_one := muOne
    strain_joined := fun i => scalar_joined _ _ _ _ (checked s w _ (classCheck_mem s i _ (by simp)))
    strain_core := strainCore
    strain_decay := fun _ => rfl
    strain_nonneg := strainNonneg
    vorticity_joined := fun i => scalar_joined _ _ _ _ (checked s w _ (classCheck_mem s i _ (by simp)))
    vorticity_core := vorticityCore
    vorticity_decay := fun _ => rfl
    eps_joined := fun i => scalar_joined _ _ _ _ (checked s w _ (epsCheck_mem s i _ (by simp)))
    eps_flat := epsFlat
    eps_decay := fun _ => rfl
    eps_nonneg := epsNonneg
    eps_steps := ?_
    mu_joined := fun i => scalar_joined _ _ _ _ (checked s w _ (muCheck_mem s i _ (by simp)))
    mu_flat := muFlat
    mu_decay := fun _ => rfl
    mu_nonneg := muNonneg
    mu_steps := ?_
    mu_eta_pos := ?_
    class_neg := ?_ }
  · intro i
    have step (b : StepBlock width) (hb : b ∈ (s.eps i).steps) :=
      step_positive b w.val (checked s w _ (epsCheck_mem s i _ (List.mem_cons_of_mem _
        (List.mem_map_of_mem hb))))
    exact ⟨step _ (by simp [EpsLayout.steps]),step _ (by simp [EpsLayout.steps]),
      step _ (by simp [EpsLayout.steps]),step _ (by simp [EpsLayout.steps]),
      step _ (by simp [EpsLayout.steps]),step _ (by simp [EpsLayout.steps]),
      step _ (by simp [EpsLayout.steps]),step _ (by simp [EpsLayout.steps])⟩
  · intro i
    exact ⟨step_positive _ _ (checked s w _ (muCheck_mem s i _ (by simp))),
      step_positive _ _ (checked s w _ (muCheck_mem s i _ (by simp)))⟩
  · intro i
    have pass := checked s w (etaCheck (s.mu i)) (muCheck_mem s i _ (by simp)) 1 zero_lt_one
    unfold Region.Mem at pass
    have pos := pass.1 origin
    exact pos.trans_eq (CellRows.endpoint_eval (.here : Slot [CVec width,R0] _) _ (s.mu i).eta origin)
  · intro i
    change decodeScalar (s.strain (s.classOf (-i))) 0 w.val = decodeScalar (s.strain (s.classOf i)) 0 w.val ∧
      decodeScalar (s.vorticity (s.classOf (-i))) 0 w.val = decodeScalar (s.vorticity (s.classOf i)) 0 w.val
    rw [classOf_neg]
    exact ⟨rfl,rfl⟩

end
end AlpogeBuckmaster.Translation.WeightEnclosure
