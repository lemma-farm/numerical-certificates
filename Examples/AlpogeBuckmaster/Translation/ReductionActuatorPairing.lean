import Certificate.ReductionActuatorPairing
import Auxiliary.OffsetEnclosure
import Translation.ReductionAdjoint
import Translation.ActuatorEnergyCandidate

namespace AlpogeBuckmaster.Translation.ReductionActuatorPairing
open NumericalCertificates RealNode Breakdown
open OffsetEnclosure (scalar scalarCoord)
open ShiftEnclosure (vectorTensor)
open private pull from Certificate.AppendBlock
open private baseArgs_eval pull_mem from Translation.AppendBlock

noncomputable section

def baseData (s : ReductionAdjoint.Layout n) (m : ℕ) (w : Tensor (Data s m)) : Tensor (ReductionAdjoint.Data s) :=
  AppendBlock.baseData (blockWidth s m) w

def packedBlock (s : ReductionAdjoint.Layout n) (m : ℕ) (w : Tensor (Data s m)) : Tensor (Block s m) :=
  AppendBlock.blockData (width s) w

def polynomial (s : ReductionAdjoint.Layout n) (m : ℕ) (w : Tensor (Data s m)) (i j : Fin (count s)) :
    Tensor (CellIntegral.Coeff m) :=
  (ShiftEnclosure.slice (.here : Slot [Block s m] _) (offset s m i j + 2)).eval (.cons (packedBlock s m w) .nil)

def error (s : ReductionAdjoint.Layout n) (m : ℕ) (w : Tensor (Data s m)) (i j : Fin (count s)) : ℝ :=
  ShiftEnclosure.packedEntry (packedBlock s m w) 0 (offset s m i j + 1)

def cap (s : ReductionAdjoint.Layout n) (m : ℕ) (w : Tensor (Data s m)) (i j : Fin (count s)) : ℝ :=
  ShiftEnclosure.packedEntry (packedBlock s m w) 0 (offset s m i j)

def radius (s : ReductionAdjoint.Layout n) (w : Tensor (ReductionAdjoint.Data s)) : ℝ :=
  ((radiusInput s).eval (.cons w .nil)).get .here scalarCoord

def target (s : ReductionAdjoint.Layout n) (w : Tensor (ReductionAdjoint.Data s)) (i j : Fin (count s)) : ℝ :=
  ((frameInput s i j).eval (.cons w .nil)).get .here scalarCoord

def tests (s : ReductionAdjoint.Layout n) (ε t : ℝ) (y : Space) : Tuple Tensor (Tests s) :=
  ActuatorEnergyCandidate.tests (rows s) ε t y

def sampled (s : ReductionAdjoint.Layout n) (m : ℕ) (w : Tensor (Data s m)) (ε t : ℝ) (y : Space) :
    Tuple Tensor (Sample s m) :=
  .cons (baseData s m w) (.cons (packedBlock s m w) (.cons (scalar ε) (.cons (scalar t) (.cons (vectorTensor y) .nil))))

attribute [local irreducible] Region.Mem

/-- The packed pairing checks preserve every check of the same reduction prefix. -/
def baseWitness (s : ReductionAdjoint.Layout n) (m : ℕ)
    (base : Certificate (ReductionAdjoint.Data s) (Tests s))
    (w : (extend s m base).witness) : base.witness :=
  ⟨baseData s m w.val, fun xs hp => by
    have args := baseArgs_eval w.val xs
    have pre : (extend s m base).premise.Mem w.val xs := (pull_mem _ _ _ _ _ _ args).mpr hp
    have h := (Region.inter_mem _ _ _ _).mp (w.property xs pre)
    exact (pull_mem _ _ _ _ _ _ args).mp h.1⟩

private theorem fold_mem {ι : Type} {P : TensorTy} {T : List TensorTy}
    (base : Region P T) (checks : ι → Region P T) (w : Tensor P) (xs : Tuple Tensor T)
    (ids : List ι) (h : (ids.foldr (fun i r => (checks i).inter r) base).Mem w xs)
    (i : ι) (hi : i ∈ ids) : (checks i).Mem w xs := by
  induction ids with
  | nil => simp at hi
  | cons head tail ih =>
    obtain ⟨first, rest⟩ := (Region.inter_mem _ _ _ _).mp h
    exact (List.mem_cons.mp hi).elim (fun eq => eq ▸ first) (ih rest)

private theorem passed (s : ReductionAdjoint.Layout n) (m : ℕ)
    (base : Certificate (ReductionAdjoint.Data s) (Tests s))
    (w : (extend s m base).witness) (i j : Fin (count s)) (hj : (rows s).rowShift.shift.adjoint j)
    (ε t : ℝ) (y : Space) (hp : base.premise.Mem (baseData s m w.val) (tests s ε t y)) :
    (pointCheck s m i j).Mem w.val (tests s ε t y) ∧
      (costCheck s m i j).Mem w.val (tests s ε t y) := by
  let xs := tests s ε t y
  have args := baseArgs_eval w.val xs
  have pre : (extend s m base).premise.Mem w.val xs := (pull_mem _ _ _ _ _ _ args).2 hp
  have checks := ((Region.inter_mem _ _ _ _).mp (w.property xs pre)).2
  have mem : (i,j) ∈ indices s := List.mem_flatMap.mpr
    ⟨j, List.mem_filter.mpr ⟨List.mem_finRange j, hj⟩, List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩⟩
  exact (Region.inter_mem _ _ _ _).mp (fold_mem _ _ _ _ _ checks (i,j) mem)

/-- All pairing queries use the same tests as the reduction certificate.
An extension of that certificate may add a premise only if it still admits
these queries. -/
def AdmitsSamples (s : ReductionAdjoint.Layout n) (base : Certificate (ReductionAdjoint.Data s) (Tests s))
    (w : Tensor (ReductionAdjoint.Data s)) : Prop :=
  ∀ ε > 0, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y, base.premise.Mem w (tests s ε t y)

/-- Recover the two positive finite residuals at every admitted pairing query. -/
theorem pairing_tests_of_witness (s : ReductionAdjoint.Layout n) (m : ℕ)
    (base : Certificate (ReductionAdjoint.Data s) (Tests s))
    (w : (extend s m base).witness) (i j : Fin (count s)) (hj : (rows s).rowShift.shift.adjoint j)
    (admitted : AdmitsSamples s base (baseData s m w.val))
    (ε t : ℝ) (y : Space) (he : 0 < ε) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (pointCheck s m i j).Mem w.val (tests s ε t y) ∧ (costCheck s m i j).Mem w.val (tests s ε t y) :=
  passed s m base w i j hj ε t y (admitted ε he t ht y)

theorem admits_reduction (s : ReductionAdjoint.Layout n) (w : Tensor (ReductionAdjoint.Data s)) :
    AdmitsSamples s (ReductionAdjoint.certificate s) w := by
  intro ε hε t _ y
  let xs := tests s ε t y
  exact (pull_mem _ _ _ _ _ _ (baseArgs_eval (a := ReductionAdjoint.width s)
    (b := AdjointEnclosure.blockWidth (ReductionAdjoint.enclosure s)) w xs)).mpr
    (ReductionAdjoint.positive_premise s w xs (fun _ => hε))

end
end AlpogeBuckmaster.Translation.ReductionActuatorPairing
