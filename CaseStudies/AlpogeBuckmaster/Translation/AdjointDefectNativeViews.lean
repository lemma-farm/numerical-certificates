import Translation.AdjointDefectNativeBudget
import Translation.AdjointDefectNativePrefix
import Translation.OffsetEnclosureProgramInputs
import Auxiliary.OffsetSum
import Auxiliary.ShiftFrame

namespace AlpogeBuckmaster.Translation.InstanceData.Reduction.Native

open NumericalCertificates RealNode Breakdown Breakdown.CertCell Breakdown.CellLayerSystem
open Breakdown.AdjointDefect Breakdown.CellReduction.Instantiation AdjointDefectEnclosure
open PotentialEntry (read_pipe)
open ShiftEnclosure (readAt slice packedEntry readAt_eval slice_packedEntry)
open private flag from Auxiliary.ParameterDomain
open private one from Translation.AppendBlock
open private radius_fits scale_fits flagAt from Auxiliary.ShiftDomain
open private rho rho_eq from Auxiliary.OffsetSum
noncomputable section

set_option maxHeartbeats 1500000

private def reductionPrefix (s : Reduction.Layout n width c e m) (a : Sources s P) :
    TensorMap [P] [ReductionCandidate.Data s.base.base.base] :=
  (linkedPrefix s a).pipeMaps (AppendBlock.prefixMap (LinkedPotentials.width s.base.base) s.base.base.extraWidth)

private theorem reductionPrefix_read (s : Reduction.Layout n width c e m) (a : Sources s P) (w : Tensor P) :
    PotentialEntry.read (reductionPrefix s a) w = ReductionAdjoint.reductionData s.base (root s (a.data w)) := by
  let l := linkedPrefix s a
  let p := AppendBlock.prefixMap (LinkedPotentials.width s.base.base) s.base.base.extraWidth
  exact (read_pipe l p w).trans (congrArg (PotentialEntry.read p) (linkedPrefix_read s a w))

private def coefficientRow (k : ℕ) (j : Fin k) : TensorMap [AdjointLinks.Coefficients k] [Vec k] :=
  tensorMap [w] =>
    letTensor r : Vec k := slice w (k+k*k+j.val*k);
    yieldTensors [r]

private theorem coefficientRow_eval (w : Tensor (AdjointLinks.Coefficients k)) (j : Fin k) :
    (coefficientRow k j).eval (.cons w .nil) = .cons (fun u => AdjointLinks.pinCoef w j (u 0)) .nil := by
  let t := (coefficientRow k j).eval (.cons w .nil)
  change t = _
  refine (one t).trans ?_
  apply congrArg (fun a : Tensor (Vec k) => Tuple.cons a .nil)
  funext u
  let i := u 0
  have eta : u = vecCoord i := by funext j; exact Fin.cases rfl (fun x => Fin.elim0 x) j
  erw [eta]
  have h := Nat.mul_le_mul_right k (Nat.succ_le_of_lt j.isLt)
  rw [Nat.succ_mul] at h
  have fits : k+k*k+j.val*k+k ≤ (AdjointLinks.Coefficients k).shape.head! := by
    change k+k*k+j.val*k+k ≤ k+k*k+k*k
    omega
  have atI := slice_packedEntry (.here : Slot [AdjointLinks.Coefficients k] _) (.cons w .nil)
    (k+k*k+j.val*k) fits i
  change (slice (.here : Slot [AdjointLinks.Coefficients k] _) (k+k*k+j.val*k)).eval
    (.cons w .nil) (vecCoord i) = AdjointLinks.pinCoef w j i
  refine atI.trans ?_
  change packedEntry w (k+k*k+j.val*k) i.val = packedEntry w (k+k*k) (j.val*k+i.val)
  unfold packedEntry
  rw [Nat.add_assoc]

private def rateRow (t : ShiftEnclosure.Layout) : TensorMap [ShapeValues.Data t] [Vec t.chart.parameters] :=
  tensorMap [w] =>
    letTensor r : Vec t.chart.parameters := slice w (ShapeValues.shiftWidth t+1);
    yieldTensors [r]

private theorem rateRow_eval (t : ShiftEnclosure.Layout) (w : Tensor (ShapeValues.Data t)) :
    (rateRow t).eval (.cons w .nil) = .cons (fun u => ShapeValues.frequencyTangent t w (u 0)) .nil := by
  let e := (rateRow t).eval (.cons w .nil)
  change e = _
  refine (one e).trans ?_
  apply congrArg (fun a : Tensor (Vec t.chart.parameters) => Tuple.cons a .nil)
  funext u
  let i := u 0
  have eta : u = vecCoord i := by funext j; exact Fin.cases rfl (fun x => Fin.elim0 x) j
  erw [eta]
  exact slice_packedEntry (.here : Slot [ShapeValues.Data t] _) (.cons w .nil)
    (ShapeValues.shiftWidth t+1) (by simp [ShapeValues.shiftWidth]) i

private def weightColumn (t : ShiftEnclosure.Layout) : TensorMap [ShiftEnclosure.Data t] [R0] :=
  tensorMap [w] =>
    letTensor x : R0 := readAt w ScalarField.weight.column;
    yieldTensors [x]

private theorem weightColumn_eval (t : ShiftEnclosure.Layout) (w : Tensor (ShiftEnclosure.Data t)) :
    (weightColumn t).eval (.cons w .nil) =
      .cons (fun _ => packedEntry w 0 ScalarField.weight.column) .nil := by
  refine congrArg (fun a : Tensor R0 => Tuple.cons a .nil) ?_
  funext o
  exact readAt_eval (.here : Slot [ShiftEnclosure.Data t] _) ScalarField.weight.column (.cons w .nil) o

private def radiusArgs (t : ShiftEnclosure.Layout) :
    TensorMap [ShiftEnclosure.Data t] [Flags t.chart.parameters,Vec t.chart.parameters,Vec t.chart.parameters,R0] :=
  tensorMap [w] =>
    letTensor a : Flags t.chart.parameters := ShiftEnclosure.flags t;
    letTensor r : Vec t.chart.parameters := slice w (ShiftEnclosure.offRadius t);
    letTensor s : Vec t.chart.parameters := slice w (ShiftEnclosure.offScale t);
    letTensor n : R0 := readAt w ScalarField.stiffRadius.column;
    yieldTensors [a,r,s,n]

private def radiusKernel (k : ℕ) : TensorMap [Flags k,Vec k,Vec k,R0] [Vec k] :=
  tensorMap [adj,radius,scale,stiff] =>
    letTensor rho : Vec k := ∑ᵀ (i) over [adj[j] as a,radius[l] as r,scale[h] as s,stiff] =>
      ((1-Expr.toReal (δ[a]))*r + Expr.toReal (δ[a])*(|stiff|/|s|))*δ[i,j]*δ[i,l]*δ[i,h];
    yieldTensors [rho]

private theorem radiusKernel_eval (d : ExtendedCertificateData k) :
    (radiusKernel k).eval (.cons (fun u => flag d.adjointSet (u 0))
      (.cons (fun u => d.radius (u 0)) (.cons (fun u => d.scale (u 0))
        (.cons (fun _ => d.stiffRadius) .nil)))) =
      .cons (fun u => coordRadius d (u 0)) .nil := by
  let args : Tuple Tensor [Flags k,Vec k,Vec k,R0] := .cons (fun u => flag d.adjointSet (u 0))
    (.cons (fun u => d.radius (u 0)) (.cons (fun u => d.scale (u 0))
      (.cons (fun _ => d.stiffRadius) .nil)))
  let e := (radiusKernel k).eval args
  change e = _
  refine (one e).trans ?_
  apply congrArg (fun a : Tensor (Vec k) => Tuple.cons a .nil)
  funext u
  let i := u 0
  have eta : u = vecCoord i := by funext j; exact Fin.cases rfl (fun x => Fin.elim0 x) j
  erw [eta]
  exact rho_eq d i

private theorem radiusArgs_eval (t : ShiftEnclosure.Layout) (w : Tensor (ShiftEnclosure.Data t)) :
    (radiusArgs t).eval (.cons w .nil) =
      .cons (fun u => if t.adjoint (u 0) then 1 else 0)
        (.cons (fun u => packedEntry w (ShiftEnclosure.offRadius t) (u 0).val)
         (.cons (fun u => packedEntry w (ShiftEnclosure.offScale t) (u 0).val)
          (.cons (fun _ => packedEntry w 0 ScalarField.stiffRadius.column) .nil))) := by
  let env : Tuple Tensor [ShiftEnclosure.Data t] := .cons w .nil
  let a := ShiftEnclosure.adjointFlags t
  let r : Tensor (Vec t.chart.parameters) := (slice (.here : Slot [ShiftEnclosure.Data t] _)
    (ShiftEnclosure.offRadius t)).eval env
  let s : Tensor (Vec t.chart.parameters) := (slice (.here : Slot [ShiftEnclosure.Data t] _)
    (ShiftEnclosure.offScale t)).eval env
  let n := (readAt (.here : Slot [ShiftEnclosure.Data t] _) ScalarField.stiffRadius.column).eval env
  change Tuple.cons (F := Tensor) (a := Flags t.chart.parameters) a
    (.cons (a := Vec t.chart.parameters) r (.cons (a := Vec t.chart.parameters) s (.cons (a := R0) n .nil))) = _
  have eta (u : Coord [t.chart.parameters]) : u = vecCoord (u 0) := by
    funext j
    exact Fin.cases rfl (fun x => Fin.elim0 x) j
  have hA : a = fun u => if t.adjoint (u 0) then 1 else 0 := by
    funext u
    exact (congrArg a (eta u)).trans (ShiftEnclosure.adjointFlags_eval t (u 0))
  have hR : r = fun u => packedEntry w (ShiftEnclosure.offRadius t) (u 0).val := by
    funext u
    refine (congrArg r (eta u)).trans ?_
    exact slice_packedEntry (.here : Slot [ShiftEnclosure.Data t] _) env _ (radius_fits t) (u 0)
  have hS : s = fun u => packedEntry w (ShiftEnclosure.offScale t) (u 0).val := by
    funext u
    refine (congrArg s (eta u)).trans ?_
    exact slice_packedEntry (.here : Slot [ShiftEnclosure.Data t] _) env _ (scale_fits t) (u 0)
  have hN : n = fun _ => packedEntry w 0 ScalarField.stiffRadius.column :=
    funext (readAt_eval _ _ env)
  rw [hA,hR,hS,hN]

/-- All maps for the adjoint-defect scalar row read the native candidate's
existing offset, shift and defect-cap tables. -/
def nativeAdjointBudget (s : Reduction.Layout n width c e m) (a : Sources s P) :
    BudgetLayout P (parameters s) :=
  let inst := s.base.base.base
  let t := (rowLayout s).rowShift.shift
  let p := reductionPrefix s a
  let h := p.pipeMaps ((OffsetEnclosure.shapePrefix inst).pipeMaps (ShapeCandidate.shiftInput (rowLayout s)))
  { scalars := a.adjointDefects
    weight := h.pipeMaps (weightColumn t)
    rate := p.pipeMaps ((OffsetEnclosure.frequencyTable inst).pipeMaps (rateRow t))
    pinCoef := fun j => p.pipeMaps ((AppendBlock.suffixMap (ReductionCandidate.width inst)
      (ReductionCandidate.linksWidth inst)).pipeMaps (coefficientRow (parameters s) j))
    coordRadius := h.pipeMaps ((radiusArgs t).pipeMaps (radiusKernel (parameters s))) }

private theorem shiftPrefix_read (s : Reduction.Layout n width c e m) (a : Sources s P) (w : Tensor P) :
    PotentialEntry.read ((reductionPrefix s a).pipeMaps ((OffsetEnclosure.shapePrefix s.base.base.base).pipeMaps
      (ShapeCandidate.shiftInput (rowLayout s)))) w = shift s (a.data w) := by
  let p := reductionPrefix s a
  let u := OffsetEnclosure.shapePrefix s.base.base.base
  let q := ShapeCandidate.shiftInput (rowLayout s)
  calc
    _ = PotentialEntry.read (u.pipeMaps q) (PotentialEntry.read p w) := read_pipe p (u.pipeMaps q) w
    _ = PotentialEntry.read q (PotentialEntry.read u (ReductionAdjoint.reductionData s.base (root s (a.data w)))) :=
      (read_pipe u q _).trans (congrArg (fun v => PotentialEntry.read q (PotentialEntry.read u v))
        (reductionPrefix_read s a w))
    _ = _ := congrArg (PotentialEntry.read q) (OffsetEnclosure.shapePrefix_read _ _)

/-- The weight, free frequency rates, pin coefficients and coordinate radii
agree with the exact rows and layer decoded from the same candidate. -/
theorem nativeAdjointBudget_matches
    (s : Reduction.Layout n width c e m) (a : Sources s P) (shells : ℕ)
    (b : TensorMap [P] [Vec (OffsetEnclosure.blockWidth (parameters s) shells)])
    (w : Tensor P) (reps : Finset (ℤ × ℤ)) (j : Fin (parameters s)) :
    BudgetMatches (nativeAdjointBudget s a) w (decodePacked s a shells b w reps).cert j
      ((entries s a shells b w).adjointDefect j) := by
  let d := (decodePacked s a shells b w reps).cert
  let r := (entries s a shells b w).adjointDefect j
  let inst := s.base.base.base
  let t := (rowLayout s).rowShift.shift
  let p := reductionPrefix s a
  let u := a.data w
  let h := p.pipeMaps ((OffsetEnclosure.shapePrefix inst).pipeMaps (ShapeCandidate.shiftInput (rowLayout s)))
  let W := shift s u
  have retained : (ReductionAdjoint.reduction s.base (root s u) (entries s a shells b w)).adjointDefect j = r :=
    congrArg (fun A : ReductionEntries (parameters s) => A.adjointDefect j) (entries_retained s a shells b w)
  have hs : h.eval (.cons w .nil) = .cons W .nil := by
    exact (one (h.eval (.cons w .nil))).trans (congrArg
      (fun a : Tensor (ShiftEnclosure.Data t) => Tuple.cons a .nil) (shiftPrefix_read s a w))
  apply budget_matches_native s a shells b w reps (nativeAdjointBudget s a) rfl j
  · change (h.pipeMaps (weightColumn t)).eval (.cons w .nil) = _
    rw [TensorMap.pipeMaps_eval, hs, weightColumn_eval]
    rfl
  · change (p.pipeMaps ((OffsetEnclosure.frequencyTable inst).pipeMaps (rateRow t))).eval (.cons w .nil) = _
    have eq : ((OffsetEnclosure.frequencyTable inst).eval (p.eval (.cons w .nil))) =
        .cons (LinkedInstantiation.freqTable inst (core s u)) .nil := by
      rw [one (p.eval _), one ((OffsetEnclosure.frequencyTable inst).eval _)]
      apply congrArg (fun a : Tensor (ShapeValues.Data t) => Tuple.cons a .nil)
      change PotentialEntry.read (OffsetEnclosure.frequencyTable inst) (PotentialEntry.read p w) = _
      exact (congrArg (PotentialEntry.read (OffsetEnclosure.frequencyTable inst)) (reductionPrefix_read s a w)).trans
        (OffsetEnclosure.frequencyTable_read inst _)
    simp only [TensorMap.pipeMaps_eval, eq, rateRow_eval]
    change _ = (Tuple.cons (F := Tensor) (a := Vec (parameters s)) (fun u : Coord [parameters s] => r.periodRate (u 0)) .nil)
    rw [← retained]
    rfl
  · let c := AppendBlock.suffixMap (ReductionCandidate.width inst) (ReductionCandidate.linksWidth inst)
    change (p.pipeMaps (c.pipeMaps (coefficientRow (parameters s) j))).eval (.cons w .nil) = _
    have eq : c.eval (p.eval (.cons w .nil)) = .cons (linked s u) .nil := by
      rw [one (p.eval _), one (c.eval _)]
      apply congrArg (fun a : Tensor (AdjointLinks.Coefficients (parameters s)) => Tuple.cons a .nil)
      change PotentialEntry.read c (PotentialEntry.read p w) = _
      rw [reductionPrefix_read]
      rfl
    simp only [TensorMap.pipeMaps_eval, eq, coefficientRow_eval]
    change _ = (Tuple.cons (F := Tensor) (a := Vec (parameters s)) (fun u : Coord [parameters s] => r.pinCoef (u 0)) .nil)
    rw [← retained]
    rfl
  · change (h.pipeMaps ((radiusArgs t).pipeMaps (radiusKernel (parameters s)))).eval (.cons w .nil) = _
    simp only [TensorMap.pipeMaps_eval, hs, radiusArgs_eval]
    have active : (fun u : Coord [parameters s] => if t.adjoint (u 0) then (1 : ℤ) else 0) =
        fun u => flag d.adjointSet (u 0) := by
      funext i
      change _ = flag (ShiftEnclosure.adjoints t) (i 0)
      exact (ShiftEnclosure.adjointFlags_eval t (i 0)).symm.trans (flagAt t (i 0))
    rw [active]
    exact radiusKernel_eval d

end
end AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
