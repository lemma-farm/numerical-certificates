import Translation.AdjointDefectNativeRowLayout
import Translation.AdjointDefectNativeCentre
import Translation.AdjointDefectNativeFree
import Translation.AdjointDefectNativeMatrixEnergy
import Translation.AdjointDefectNativeEnergyFields
import Translation.AdjointDefectBudgetRows
import Translation.InstanceDataReductionNativeInputs

namespace AlpogeBuckmaster.Translation.InstanceData.Reduction.Native

open NumericalCertificates RealNode Breakdown Breakdown.CertCell Breakdown.CellLayerSystem
open Breakdown.AdjointDefect Breakdown.CellReduction.Instantiation AdjointDefectEnclosure
open FourierReference
open private rowRadial freeRadial rowEnergyLayouts rowSecants nativeRowWitness rootPinWitness
  nativeMatrixPass from Translation.AdjointDefectNativeRowLayout

noncomputable section

attribute [local irreducible] CellMesh.certificate RowFamily.certificate
  LinkedPotentials.certificate Reduction.certificate
set_option maxHeartbeats 1900000
set_option maxRecDepth 2500

private theorem nativeActive (s : Reduction.Layout n width c e m) (a : Sources s P) (w : Tensor P)
    (v : InputLayout s a) : (decodePacked s a v.shells v.offset w v.reps).cert.adjointSet = (nativePotentialLayout s).active := by
  with_unfolding_all rfl

private theorem nativeScale (s : Reduction.Layout n width c e m) (a : Sources s P) (w : Tensor P)
    (v : InputLayout s a) (pass : IncludedAt (a.data w) (Reduction.certificate s).premise (Reduction.certificate s).conclusion)
    (i : Fin (parameters s)) : (decodePacked s a v.shells v.offset w v.reps).cert.scale i ≠ 0 := by
  let u := a.data w
  let witness : (Reduction.certificate s).witness := ⟨u,pass⟩
  let R := Reduction.rootWitness s witness
  let B := entries s a v.shells v.offset w
  let D := decodedData s a w v.reps B.offset
  let nEq := mesh_count s a w v.reps B.offset
  let A := Reduction.ambient s u D nEq
  exact ReductionAdjointDefect.scales_ne_zero s.base R v.reps A nEq B i

private theorem nativeRowEnergyCap (s : Reduction.Layout n width c e m) (a : Sources s P)
    (l : AdjointDefectLayout s P) (j : Fin (parameters s)) (c : AdjointDefectScalars.Cap) (w : Tensor P) :
    cap (rowRadial s a l j c) w = AdjointDefectScalars.energyBound a.adjointDefects w j c := by
  change ((AdjointDefectScalars.energyCap a.adjointDefects j c).eval (.cons w .nil)).get
    .here (fun i => Fin.elim0 i) = _
  rw [AdjointDefectScalars.energyCap_eval]
  rfl

attribute [local irreducible] decodePacked entries DualBounded
  nativeAdjointRows nativeDefectKnots nativeCentreSecant nativeFreeSecant nativeTangentValue nativeAdjointValue

/-- Soundness for the entire finite family of adjoint-defect tests on its
original packed reduction and query domain. -/
theorem adjoint_defects_of_nativeRows (s : Reduction.Layout n width c e m) (a : Sources s P)
    (v : InputLayout s a) (l : AdjointDefectLayout s P) (w : (nativeAdjointRows s a l).witness)
    (pass : IncludedAt (a.data w.val) (Reduction.certificate s).premise (Reduction.certificate s).conclusion)
    (agree : ∀ (c : ProfileField.Chart) (rs : List ProfileField.Member)
      (u : (ProfileField.certificate c rs).witness), ProfileField.AgreesWithPaper c rs u.val)
    (symmetry : ∀ (c : ProfileField.Chart) (rs : List ProfileField.Member)
      (u : (ProfileField.certificate c rs).witness) (Q : Tensor (Vec c.parameters)),
      ConjugateKeys (ProfileField.movedShapeParams c rs u.val Q) (ProfileField.givenJets c rs u.val).model ∧
      FlipKeys (ProfileField.movedShapeParams c rs u.val Q) (ProfileField.givenJets c rs u.val).model) :
    let I := v.inputs s a w.val
    ∀ j ∈ I.D.cert.adjointSet, AdjointDefectBounded I.D.cert j (I.B.adjointDefect j) := by
  dsimp only
  simp only [v.layer_eq s a w.val, v.entries_eq s a w.val]
  let d := (decodePacked s a v.shells v.offset w.val v.reps).cert
  let rows := (entries s a v.shells v.offset w.val).adjointDefect
  change ∀ j : Fin (parameters s), j ∈ d.adjointSet → AdjointDefectBounded d j (rows j)
  intro j hj
  let r := rows j
  have active : j ∈ (nativePotentialLayout s).active := nativeActive s a w.val v ▸ hj
  let b := nativeAdjointBudget s a
  let radial := rowEnergyLayouts s a l j
  let sec := rowSecants s a l j
  let check := nativeRowWitness s a l w j active
  let E := bundleEnergyWitness radial b j sec check
  let ew (a : EnergyLayout P (adjointProfiles s) (parameters s)) (h : a ∈ radial) :=
    energyWitnessOfBundle radial b j E a h
  let R := rowRadial s a l j
  let F := freeRadial s a l j
  have geom := nativeDefectKnots_geometry s a w.val pass
  have matchBudget : BudgetMatches b w.val d j r := nativeAdjointBudget_matches s a v.shells v.offset w.val v.reps j
  have budgetPass := budgets_of_bundle radial b j E
  have capθ : cap (R .theta) w.val = r.centreNumbers.theta :=
    (nativeRowEnergyCap s a l j .theta w.val).trans (matchBudget.cap .theta)
  have capφ : cap (R .phiGrad) w.val = r.centreNumbers.phiGrad :=
    (nativeRowEnergyCap s a l j .phiGrad w.val).trans (matchBudget.cap .phiGrad)
  have capFlux : cap (R .flux) w.val = r.centreNumbers.flux :=
    (nativeRowEnergyCap s a l j .flux w.val).trans (matchBudget.cap .flux)
  have capTime : 2 * cap (R .timeDual) w.val = r.timeDual := by
    rw [nativeRowEnergyCap s a l j .timeDual w.val]
    change 2 * (AdjointDefectScalars.cap b.scalars w.val j .timeDual / 2) = _
    rw [matchBudget.cap .timeDual]
    change 2 * (r.timeDual / 2) = r.timeDual
    ring
  have capPin : cap (R .pinError) w.val = r.pinError :=
    (nativeRowEnergyCap s a l j .pinError w.val).trans (matchBudget.cap .pinError)
  have capRound : cap (R .pinRound) w.val = r.pinRound :=
    (nativeRowEnergyCap s a l j .pinRound w.val).trans (matchBudget.cap .pinRound)
  have theta := nativeThetaEnergy s a v.shells v.offset j active (R .theta)
    (ew (nativeThetaLayout s a j (R .theta)) (by simp [radial,rowEnergyLayouts,R])) pass geom.1 geom.2
  have phi := nativePhiEnergy s a v.shells v.offset j active (R .phiGrad) w.val
    (ew (R .phiGrad) (by simp [radial,rowEnergyLayouts,R])).property pass geom.1 geom.2
    (fun q σ y h hh ε he => (nativeMatrixPass s a l w j active q σ y h ε hh he).1)
  have flux := nativeFluxEnergy s a v.shells v.offset j active (R .flux)
    (ew (nativeFluxLayout s a j (R .flux)) (by simp [radial,rowEnergyLayouts,R])) pass geom.1 geom.2
  have time := nativeTimeDual s a v.shells v.offset j active (R .timeDual) w.val
    (ew (nativeTimeLayout s a j (R .timeDual)) (by simp [radial,rowEnergyLayouts,R])).property
    pass agree geom.1 geom.2
  have pinError := nativePinErrorEnergy s a v.shells v.offset j (R .pinError) w.val
    (ew (nativePinErrorLayout s a j (R .pinError)) (by simp [radial,rowEnergyLayouts,R])).property
    pass agree geom.1 geom.2
  have pinRound := nativePinRound s a v.shells v.offset v.reps j active (R .pinRound) w.val
    (ew (R .pinRound) (by simp [radial,rowEnergyLayouts,R])).property pass geom.1 geom.2
    l.pinLipschitz (rootPinWitness s a l w) rfl
    (fun i σ y h hh ε he => (nativeMatrixPass s a l w j active (fun _ => 0) σ y h ε hh he).2 i) capRound
  let p := nativeDefectParam s a
  have fixed (q : Fin (parameters s) → ℝ) (hq : q ∈ d.params) : FixesCoefficient p w.val q :=
    nativeDefectParam_fixed s a w.val pass v.shells v.offset v.reps q hq
  have centreCap : 2*cap (R .remainder) w.val = r.centreNumbers.remainder := by
    rw [nativeRowEnergyCap s a l j .remainder w.val]
    change 2*(AdjointDefectScalars.cap b.scalars w.val j .remainder / 2) = _
    rw [matchBudget.cap .remainder]
    change 2*(r.centreNumbers.remainder / 2) = r.centreNumbers.remainder
    ring
  let ec := ew (R .remainder) (by simp [radial,rowEnergyLayouts,R])
  have centreSign : 0 ≤ r.centreNumbers.remainder :=
    centreCap ▸ mul_nonneg (by norm_num) (cap_nonneg (R .remainder) ec)
  have centre (q : Fin (parameters s) → ℝ) (hq : q ∈ d.params) :
      DualBounded (remainderField d.weight (r.centreResidual q) r.pinFlux r.centrePotential)
        r.centreNumbers.remainder := by
    rw [← centreCap, nativeCentreTarget_eq s a v.shells v.offset w.val v.reps j q]
    apply dual_of_radial_secant_checks (R .remainder) ec q (nativeCentreSecant s a j) _ geom.1 geom.2
    · exact nativeCentre_ae_tendsto s a v.shells v.offset w.val v.reps pass agree symmetry j active q
    · intro σ _ y h hh ε he
      have hpass := pass_from_secantBundle radial b j sec check (R .remainder)
        (projectSecant p (nativeCentreSecant s a j)) (by simp [sec,rowSecants,R,p]) q σ y h hh ε he
      rw [show ec.val = check.val from rfl]
      simpa only [radialSecantMargin_projectSecant p (R .remainder) (nativeCentreSecant s a j)
        check.val q σ y h ε (fun i => Fin.elim0 i) (fixed q hq)] using hpass
  have weights : ∀ i, 0 ≤ AdjointDefectScalars.freeWeight a.adjointDefects w.val j i := by
    intro i
    have h := AdjointDefectScalars.freeBudget_of_checks a.adjointDefects w.val j
      (fun ε he => by
        have checked := budgetPass ε he
        simp only [rowBudgets, Region.inter_mem] at checked
        exact checked.1)
    exact (h.1 i).le
  have freeValue : EnergyChecks w.val (adjointProfiles s) d.params
      (fun q σ y => (∑ i, AdjointDefectScalars.freeWeight a.adjointDefects w.val j i *
        ‖r.free q i σ y‖^2) * ‖r.field σ y‖^2) (cap (R .freeValue) w.val) :=
    freeValueEnergy (R .freeValue) a.adjointDefects j
    (fun i => projectField p (nativeTangentValue s a i)) (nativeAdjointValue s a j)
    (ew _ (by simp [radial,rowEnergyLayouts,R,p])) d.params r.free r.field weights
    (fun q hq σ y i => (projectField_eval p (nativeTangentValue s a i) w.val q σ y (fixed q hq)).trans
      (nativeTangentValue_eval s a v.shells v.offset w.val pass agree j i q σ y))
    (fun q _ σ y => nativeAdjointValue_eval s a v.shells v.offset w.val pass agree j active q σ y)
    geom.1 geom.2
  have capFree : cap (R .freeValue) w.val = r.freeValue :=
    (nativeRowEnergyCap s a l j .freeValue w.val).trans (matchBudget.cap .freeValue)
  rw [show AdjointDefectScalars.freeWeight a.adjointDefects w.val j = r.freeWeight from matchBudget.freeWeight,
    capFree] at freeValue
  have freeDual (i : Fin (parameters s)) (q : Fin (parameters s) → ℝ) (hq : q ∈ d.params) :
      DualBounded (fun σ y => transposeApply (fderiv ℝ (r.free q i σ) y) (r.field σ y))
        (AdjointDefectScalars.dualBound a.adjointDefects w.val j i) := by
    have radialMember : F i ∈ radial := by
      apply List.mem_append_right
      exact List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩
    have secantMember : (F i,projectSecant p (nativeFreeSecant s a j i)) ∈ sec := by
      apply List.mem_cons_of_mem
      exact List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩
    apply native_free_dual_of_checks s a v.shells v.offset j i active (F i) rfl (ew _ radialMember)
      pass agree symmetry q geom.1 geom.2
    intro σ _ y h hh ε he
    have hp := pass_from_secantBundle radial b j sec check (F i) _ secantMember q σ y h hh ε he
    rw [show (ew (F i) radialMember).val = check.val from rfl]
    simpa only [radialSecantMargin_projectSecant p (F i) (nativeFreeSecant s a j i)
      check.val q σ y h ε (fun i => Fin.elim0 i) (fixed q hq)] using hp
  exact adjoint_defect_of_budgets b w.val d j r matchBudget budgetPass
    (fun i _ => nativeScale s a w.val v pass i) (capθ ▸ theta) (capφ ▸ phi) (capFlux ▸ flux)
      centreSign centre freeValue freeDual (capTime ▸ time) (capPin ▸ pinError) pinRound.1 pinRound.2

end
end AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
