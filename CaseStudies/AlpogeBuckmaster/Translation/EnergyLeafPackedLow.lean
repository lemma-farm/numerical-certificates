import Certificate.EnergyLeafMomentMaps
import Translation.EnergyLeafScalarPrograms
import Translation.EnergyLeafBasis
import Translation.EnergyLeafInverse
import Translation.EnergyLeafLowSlots
import Translation.CellCalculusRecord

namespace AlpogeBuckmaster.Translation.EnergyLeaf

open NumericalCertificates RealNode CellPolynomials ComplexNode Polynomial
open Breakdown.CellCert.CellAnalysis Breakdown.CellCert.CellEnergy Breakdown.CellCert.CellFormula
open TensorMap (pipeMaps_eval pairMaps_eval)
open private slotComponent slotRadial slotHeight from Translation.EnergyLeafLowSlots
open private sum_cons from Auxiliary.EnergyLeafLowSlots
open private gateC gateC_eq from Auxiliary.TreeGaugeKernel
noncomputable section

/-- Keep the lower triangular basis coefficients used by the physical polynomial. -/
def slotBasisMap (source : TensorMap [P] [Mat count count]) (q : ℕ) (hq : q < count) :
    TensorMap [P] [BasisCoefficients q] :=
  matrixEntries (q+1) fun j i =>
    if i ≤ j then source.pipeMaps (realEntry (j.castLE (Nat.succ_le_of_lt hq))
      (i.castLE (Nat.succ_le_of_lt hq))) else realLiteral 0

theorem slotBasisMap_eval (source : TensorMap [P] [Mat count count]) (q : ℕ) (hq : q < count)
    (w : Tensor P) :
    ((slotBasisMap source q hq).eval (.cons w .nil)).get .here =
      slotBasisTable q (basisCoefficient ((source.eval (.cons w .nil)).get .here)) := by
  funext o
  let j : Fin (q+1) := o 0
  let i : Fin (q+1) := o 1
  have eta : pairCoord j i = o := by
    funext a
    exact Fin.cases rfl (fun b => Fin.cases rfl (fun c => Fin.elim0 c) b) a
  rw [← eta]
  unfold slotBasisMap
  rw [matrixEntries_eval]
  by_cases h : i ≤ j
  · rw [ite_eq_left h]
    change readReal (source.pipeMaps (realEntry (j.castLE _) (i.castLE _))) w = _
    rw [readReal, pipeMaps_eval, CellCalculusRecord.projection_tuple source w]
    change readReal (realEntry (j.castLE _) (i.castLE _)) (CellCalculusRecord.project source w) = _
    rw [realEntry_eval]
    change _ = if i.val ≤ j.val then basisCoefficient _ j.val i.val else 0
    have hj := j.isLt.trans_le (Nat.succ_le_of_lt hq)
    have hi := i.isLt.trans_le (Nat.succ_le_of_lt hq)
    have hij : i.val ≤ j.val := h
    rw [ite_eq_left hij, basisCoefficient, dite_eq_left ⟨hj,hi⟩]
    rfl
  · rw [ite_eq_right h]
    change readReal (realLiteral 0) w = if i.val ≤ j.val then basisCoefficient _ j.val i.val else 0
    have hij : ¬ i.val ≤ j.val := h
    simp only [realLiteral_eval, Int.cast_zero, ite_eq_right hij]

def selectSlotGram (i : Fin 12) (j l : Fin (q+1)) (i' : Fin 12) (j' l' : Fin (q+1)) :
    ComplexMap (SlotGram q) :=
  tensorMap [g] =>
    letTensor v : C0 := ∑ᵀ over [g[a,b,c,d,e,f] as x] =>
      x * δ[a,.integer i.val] * δ[b,.integer j.val] * δ[c,.integer l.val] *
      δ[d,.integer i'.val] * δ[e,.integer j'.val] * δ[f,.integer l'.val];
    yieldTensors [v]

theorem selectSlotGram_eval (w : Tensor (SlotGram q)) (i : Fin 12) (j l : Fin (q+1))
    (i' : Fin 12) (j' l' : Fin (q+1)) :
    readComplex (selectSlotGram i j l i' j' l') w = w (slotGramCoord i j l i' j' l') := by
  change (∑ o : Coord [12,q+1,q+1,12,q+1,q+1], w o *
    gateC (o 0) i * gateC (o 1) j * gateC (o 2) l *
    gateC (o 3) i' * gateC (o 4) j' * gateC (o 5) l') = _
  simp_rw [sum_cons (s := [q+1,q+1,12,q+1,q+1]), sum_cons (s := [q+1,12,q+1,q+1]),
    sum_cons (s := [12,q+1,q+1]), sum_cons (s := [q+1,q+1]), sumMatrix]
  change (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f, w (slotGramCoord a b c d e f) * gateC a i *
    gateC b j * gateC c l * gateC d i' * gateC e j' * gateC f l') = _
  simp [gateC_eq,mul_ite]

def lowGramMap (field : TensorMap [P] [LocalCoefficients dr dz])
    (rad height : TensorMap [P] [BasisCoefficients q]) (K : MomentWalls P) :
    TensorMap [P] [SlotGram q] :=
  (field.pairMaps (rad.pairMaps (height.pairMaps (K.rLo.pairMaps
    (K.rHi.pairMaps (K.zLo.pairMaps K.zHi)))))).pipeMaps (localSlotGram q dr dz)

private theorem scalarRead (f : RealMap P) (w : Tensor P) :
    f.eval (.cons w .nil) = .cons (fun _ => readReal f w) .nil := by
  rw [CellCalculusRecord.projection_tuple f w]
  congr 1
  funext o
  have h : o = zeroCoord := funext fun i => Fin.elim0 i
  rw [h]
  rfl

theorem lowGramMap_eval (field : TensorMap [P] [LocalCoefficients dr dz])
    (rad height : TensorMap [P] [BasisCoefficients q]) (K : MomentWalls P) (w : Tensor P) :
    (lowGramMap field rad height K).eval (.cons w .nil) =
      (localSlotGram q dr dz).eval
        (slotGramArgs (CellCalculusRecord.project field w) (CellCalculusRecord.project rad w)
          (CellCalculusRecord.project height w) (readReal K.rLo w) (readReal K.rHi w)
          (readReal K.zLo w) (readReal K.zHi w)) := by
  simp only [lowGramMap, pipeMaps_eval, pairMaps_eval, CellCalculusRecord.projection_tuple field w,
    CellCalculusRecord.projection_tuple rad w, CellCalculusRecord.projection_tuple height w, scalarRead,
    slotGramArgs, Tuple.append]

def lowEnergyEntry {D : Type} [DecidableEq D] {modes : Finset ℤ} {Q q : ℕ}
    (I : LowIndex D modes Q q) (ord : (modes × LowSlot Q) ≃ Fin size)
    (gram : TensorMap [P] [SlotGram Q]) (d d' : D) : ComplexMap P :=
  complexSum (List.ofFn fun i =>
    complexSum (List.ofFn fun j =>
      let a := ord.symm i
      let b := ord.symm j
      if a.1 = b.1 ∧ d = slotIndex I a.1 a.2 ∧ d' = slotIndex I b.1 b.2 then
        gram.pipeMaps (selectSlotGram
          (slotComponent a.2) (slotRadial a.2) (slotHeight a.2)
          (slotComponent b.2) (slotRadial b.2) (slotHeight b.2))
      else complexLiteral 0 0))

theorem lowEnergyEntry_eval {D : Type} [DecidableEq D] {modes : Finset ℤ} {Q q : ℕ}
    (I : LowIndex D modes Q q) (ord : (modes × LowSlot Q) ≃ Fin size)
    (gram : TensorMap [P] [SlotGram Q]) (d d' : D) (w : Tensor P) :
    readComplex (lowEnergyEntry I ord gram d d') w =
      formOfRows (slotRow I) (fun a b =>
        if a.1 = b.1 then CellCalculusRecord.project gram w
          (slotGramCoord (slotComponent a.2) (slotRadial a.2) (slotHeight a.2)
            (slotComponent b.2) (slotRadial b.2) (slotHeight b.2)) else 0) d d' := by
  unfold lowEnergyEntry
  simp only [complexSum_eval, List.map_ofFn, List.sum_ofFn, Function.comp_def, formOfRows]
  rw [← ord.symm.sum_comp]
  apply Finset.sum_congr rfl
  intro a _
  rw [← ord.symm.sum_comp]
  apply Finset.sum_congr rfl
  intro b _
  have zero : readComplex (complexLiteral 0 0) w = 0 := rfl
  simp only [slotRow]
  by_cases hMode : (ord.symm a).1 = (ord.symm b).1
  · rw [ite_eq_left hMode]
    by_cases hLeft : d = slotIndex I (ord.symm a).1 (ord.symm a).2
    · rw [ite_eq_left hLeft]
      by_cases hRight : d' = slotIndex I (ord.symm b).1 (ord.symm b).2
      · rw [ite_eq_left (And.intro hMode (And.intro hLeft hRight)), ite_eq_left hRight]
        simp only [map_one, one_mul, mul_one]
        unfold readComplex
        rw [pipeMaps_eval, CellCalculusRecord.projection_tuple gram w]
        exact selectSlotGram_eval _ _ _ _ _ _ _
      · simp [hRight, zero]
    · simp [hLeft, zero]
  · simp [hMode, zero]

end
end AlpogeBuckmaster.Translation.EnergyLeaf
