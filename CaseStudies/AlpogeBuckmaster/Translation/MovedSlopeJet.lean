import Translation.MovedSlopeFormula
import Translation.StepChartJetMap
import Translation.MovedKeyPhase

namespace AlpogeBuckmaster.Translation.ProfileKey
open NumericalCertificates RealNode ShiftEnclosure Breakdown.CellReduction.Instantiation
open private stepJetInputs slopeJetInputs slopeJetHeader slopeJetRate slopeJetCombine from Certificate.MovedSlopeJet
open private stepSize rates from Certificate.ProfileKey
open private sumPositions lookup from NumericalCertificates.Real
open private withInputs inputRefs liftRefs withBound withVars scalarSlot from NumericalCertificates.DSL
noncomputable section

private theorem slopeJetInputs_eval (l : Layout) (w : Tensor (Data l))
    (t x : ℝ) (y : Tensor (Vec 3)) (r s : ℝ) (q : Tensor (Vec l.parameters)) (σ : ℝ) :
    let env : Tuple Tensor (Prepared l) := .cons w (.cons (fun _ => t) (.cons (fun _ => x)
      (.cons y (.cons (fun _ => r) (.cons (fun _ => s) (.cons q (.cons (fun _ => σ) .nil)))))))
    (slopeJetInputs l).eval env =
      .cons (fun _ => packedEntry w 0 0) (.cons (fun _ => packedEntry w 0 (stepSize l))
        (.cons (fun _ => packedEntry w 0 (stepSize l+1)) (.cons (fun _ => t)
          (.cons (fun _ => phaseRate (fun i => packedEntry w (rates l) i.val) (fun i => q (vecCoord i)))
            .nil)))) := by
  intro env
  let input : Tuple Tensor [Data l] := .cons w .nil
  let read (i : ℕ) : Tensor R0 := (readAt (.here : Slot [Data l] _) i).eval input
  have re (i : ℕ) : read i = fun _ => packedEntry w 0 i := by
    funext a
    exact readAt_eval _ _ input a
  have hd : (slopeJetHeader l).eval env =
      .cons (fun _ => packedEntry w 0 0) (.cons (fun _ => packedEntry w 0 (stepSize l))
        (.cons (fun _ => packedEntry w 0 (stepSize l+1)) (.cons (fun _ => t) .nil))) := by
    change Tuple.cons (read 0) (.cons (read (stepSize l)) (.cons (read (stepSize l+1))
      (.cons (a := R0) (fun _ => t) .nil))) = _
    rw [re,re,re]
  have dr : (slopeJetRate l).eval env = .cons
      (fun _ => phaseRate (fun i => packedEntry w (rates l) i.val) (fun i => q (vecCoord i))) .nil := by
    let v : Tensor (Vec l.parameters) := (ShiftEnclosure.slice (.here : Slot [Data l] _) (rates l)).eval input
    let gate (a b : Fin l.parameters) : ℝ := ((if (a.val : ℤ)-b.val=0 then 1 else 0 : ℤ) : ℝ)
    have sel (a b : Fin l.parameters) : gate a b = if a=b then 1 else 0 := by
      by_cases e : a=b <;> simp [gate,sub_eq_zero,e,Fin.ext_iff.symm]
    have width : rates l + l.parameters ≤ (Data l).shape.head! := by
      change rates l + l.parameters ≤ rates l + l.parameters + _ + _
      omega
    have hv (i : Fin l.parameters) : v (vecCoord i) = packedEntry w (rates l) i.val :=
      slice_packedEntry (.here : Slot [Data l] _) input (rates l) width i
    let f (_ : Coord []) : ℝ := ∑ a : Coord [l.parameters], ∑ b : Coord [l.parameters],
      v a*q b*gate (a 0) (b 0)
    change Tuple.cons (F := Tensor) (a := R0) f .nil = _
    have eq (u : Coord []) : f u =
        phaseRate (fun i => packedEntry w (rates l) i.val) (fun i => q (vecCoord i)) := by
      dsimp only [f]
      simp_rw [sumVector]
      change (∑ a : Fin l.parameters, ∑ b : Fin l.parameters, v (vecCoord a)*q (vecCoord b)*gate a b) = _
      simp only [sel,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true,hv]
      rfl
    rw [funext eq]
  rw [slopeJetInputs,TensorMap.pairMaps_eval,hd,dr]
  rfl

private theorem slopeJetCombine_eval (j : ℤ) (L A B rate t : ℝ) (S : StepProfile) :
    let env : Tuple Tensor [R0,R0,R0,R0,R0,R0,R0,R0] :=
      .cons (fun _ => L) (.cons (fun _ => A) (.cons (fun _ => B) (.cons (fun _ => t)
        (.cons (fun _ => rate) (.cons (fun _ => StepPhase.chartJet S 0 t)
          (.cons (fun _ => StepPhase.chartJet S 1 t) (.cons (fun _ => StepPhase.chartJet S 2 t) .nil)))))))
    (slopeJetCombine j).eval env = .cons (fun _ => slopeFormula j L A B rate S t)
      (.cons (fun _ => slopeFormulaT j L A B rate S t)
        (.cons (fun _ => slopeFormulaTT j L A B rate S t) .nil)) := by
  intro env
  let o : Coord [] := fun i => Fin.elim0 i
  have single (f : Coord [] → ℝ) : (∑ u : Coord [], f u) = f o := by
    rw [Finset.sum_eq_single o]
    · intro a _ h
      exact (h (funext (fun i => Fin.elim0 i))).elim
    · simp
  simp only [slopeJetCombine, env, withInputs, inputRefs, liftRefs, withBound, withVars, scalarSlot,
    TensorMap.eval, Step.eval, selectTensors, Tuple.get, sumPositions, lookup, Expr.eval, single]
  rfl

theorem movedSlopeJet_eval (l : Layout) (key : Key) (v : Tensor (Data l))
    (t x : ℝ) (y : Tensor (Vec 3)) (r s : ℝ) (q : Tensor (Vec l.parameters)) (σ : ℝ)
    (w : (StepPhase.certificate l.stepCells l.stepDegree).witness)
    (step : block v 0 (StepPhase.Data l.stepCells l.stepDegree).shape.head! = w.val)
    (ht : 0 ≤ t) (ht1 : t < 1) :
    let env : Tuple Tensor (Prepared l) := .cons v (.cons (fun _ => t) (.cons (fun _ => x)
      (.cons y (.cons (fun _ => r) (.cons (fun _ => s) (.cons q (.cons (fun _ => σ) .nil)))))))
    let L := packedEntry v 0 0
    let A := packedEntry v 0 (stepSize l)
    let B := packedEntry v 0 (stepSize l+1)
    let rate := phaseRate (fun i => packedEntry v (rates l) i.val) (fun i => q (vecCoord i))
    let S := StepPhase.decode l.stepCells l.stepDegree w.val
    (movedSlopeJet l key).eval env = .cons (fun _ => slopeFormula key.phaseIndex L A B rate S t)
      (.cons (fun _ => slopeFormulaT key.phaseIndex L A B rate S t)
        (.cons (fun _ => slopeFormulaTT key.phaseIndex L A B rate S t) .nil)) := by
  intro env L A B rate S
  rw [movedSlopeJet,TensorMap.pipeMaps_eval,TensorMap.pairMaps_eval,TensorMap.pipeMaps_eval]
  rw [show _ = _ from slopeJetInputs_eval l v t x y r s q σ]
  have gather : (stepJetInputs l).eval env =
      .cons (block v 0 (StepPhase.Data l.stepCells l.stepDegree).shape.head!) (.cons (fun _ => t) .nil) := rfl
  rw [gather,step,StepPhase.chartJetMap_eval w ht ht1]
  exact slopeJetCombine_eval _ L A B rate t S

end
end AlpogeBuckmaster.Translation.ProfileKey

namespace AlpogeBuckmaster.Translation.ProfileField
open NumericalCertificates RealNode ShiftEnclosure Breakdown Breakdown.CertCell.GivenShape
open Breakdown.CellReduction.Instantiation
open Breakdown.CellCert.GivenFields (heightRatio)
open ProfileKey (MeshLayout Key Prepared movedSlopeJet block)
open private step_block from Translation.MovedKeyPhase
open private stepSize rates from Certificate.ProfileKey
noncomputable section

private abbrev stepWidth (c : Chart) := (StepPhase.Data c.stepCells c.stepDegree).shape.head!

theorem movedSlopeJet_prepared (c : Chart) (rs : List Member) (g : MeshLayout) (key : Key)
    (w : (certificate c rs).witness) (v : Tensor (ProfileKey.Data (layout c g)))
    (head : ∀ i < header c, packedEntry v 0 i = packedEntry w.val 0 i)
    (q : Tensor (Vec c.parameters)) (σ t x : ℝ) (y : Space) (ht : 0 ≤ t) (ht1 : t < 1) :
    let env : Tuple Tensor (Prepared (layout c g)) := .cons v (.cons (fun _ => t)
      (.cons (fun _ => x) (.cons (vectorTensor y) (.cons (fun _ => ‖y‖)
        (.cons (fun _ => ‖y‖^2) (.cons q (.cons (fun _ => σ) .nil)))))))
    let jet (o : Fin 3) := movedChartSlope c rs w.val q key.phaseIndex o t
    (movedSlopeJet (layout c g) key).eval env =
      .cons (fun _ => jet 0) (.cons (fun _ => jet 1) (.cons (fun _ => jet 2) .nil)) := by
  intro env jet
  have stepEq : block v 0 (stepWidth c) = stepData c rs w.val := by
    apply step_block c rs w.val v _ head
    change stepWidth c ≤ stepWidth c + 2 + c.parameters + _ + _
    omega
  have eval := ProfileKey.movedSlopeJet_eval (layout c g) key v t x (vectorTensor y) ‖y‖ (‖y‖^2)
    q σ (stepWitness c rs w) stepEq ht ht1
  dsimp only at eval
  change (movedSlopeJet (layout c g) key).eval env = _ at eval
  rw [eval]
  have a : packedEntry v 0 (stepSize (layout c g)) = packedEntry w.val 0 (stepWidth c) :=
    head _ (by change stepWidth c < stepWidth c + 2 + c.parameters; omega)
  have b : packedEntry v 0 (stepSize (layout c g)+1) = packedEntry w.val 0 (stepWidth c+1) :=
    head _ (by change stepWidth c+1 < stepWidth c + 2 + c.parameters; omega)
  have L : packedEntry v 0 0 = (shapeParams c rs w.val).chartLength := by
    rw [head 0 (by change 0 < stepWidth c + 2 + c.parameters; omega)]
    have eL : (shapeParams c rs w.val).chartLength = vectorEntry (stepData c rs w.val) 0 :=
      sum_delta_vector _ 0
    rw [eL]
    change vectorEntry w.val 0 = vectorEntry (stepData c rs w.val) 0
    have hs : 0 < stepWidth c := by change 0 < 1 + _ + _; omega
    have hw : 0 < (Data c rs).shape.head! := by change 0 < stepWidth c + 2 + c.parameters + _ + _; omega
    have atZero {n : ℕ} (u : Tensor (Vec n)) (hn : 0 < n) :
        vectorEntry u 0 = u (vecCoord ⟨0,hn⟩) := by simp [vectorEntry,hn]
    exact (atZero w.val hw).trans ((stepData_entry c rs w.val ⟨0,hs⟩ ⟨0,hw⟩ rfl).symm.trans
      (atZero (stepData c rs w.val) hs).symm)
  have rate : (fun i : Fin c.parameters => packedEntry v (rates (layout c g)) i.val) =
      decodedPhaseRate c rs w.val := by
    funext i
    simp only [decodedPhaseRate]
    change packedEntry v (stepWidth c+2) i.val = packedEntry w.val (stepWidth c+2) i.val
    have add {n : ℕ} (u : Tensor (Vec n)) : packedEntry u (stepWidth c+2) i.val =
        packedEntry u 0 (stepWidth c+2+i.val) := by simp only [packedEntry,Nat.zero_add]
    rw [add v,add w.val]
    apply head
    change stepWidth c+2+i.val < stepWidth c+2+c.parameters
    omega
  have drift : phaseRate (fun i : Fin (layout c g).parameters =>
      packedEntry v (rates (layout c g)) i.val) (fun i => q (vecCoord i)) =
      phaseRate (decodedPhaseRate c rs w.val) (fun i => q (vecCoord i)) := by
    change phaseRate (fun i : Fin c.parameters => packedEntry v (rates (layout c g)) i.val)
      (fun i => q (vecCoord i)) = _
    rw [rate]
  dsimp only [jet,movedChartSlope]
  rw [L,a,b]
  let A := packedEntry w.val 0 (stepWidth c)
  let B := packedEntry w.val 0 (stepWidth c+1)
  let S := StepPhase.decode c.stepCells c.stepDegree (stepData c rs w.val)
  let len := (shapeParams c rs w.val).chartLength
  let out (d : ℝ) : Tuple Tensor [R0,R0,R0] :=
    .cons (fun _ => ProfileKey.slopeFormula key.phaseIndex len A B d S t)
      (.cons (fun _ => ProfileKey.slopeFormulaT key.phaseIndex len A B d S t)
        (.cons (fun _ => ProfileKey.slopeFormulaTT key.phaseIndex len A B d S t) .nil))
  exact congrArg out drift

end
end AlpogeBuckmaster.Translation.ProfileField
