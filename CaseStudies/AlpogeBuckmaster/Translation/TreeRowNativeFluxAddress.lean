import Translation.TreeRowNativeFlux
import Translation.TreeRowNativeChecks

namespace AlpogeBuckmaster.Translation.TreeRowNative

open NumericalCertificates RealNode Breakdown.CertCell CellCalculus
open Breakdown.CellCert.CellFormula
open TreeCandidate.Program CellReductionCredit
open CellCalculusRecord (FiniteLayout NativeVar)
open private datumType_eq layout_eq from Translation.TreeRowNative
noncomputable section

attribute [local irreducible] Region.Mem

variable {n k : ℕ} {P Q : TensorTy} {shift : RowShift.Layout n}
variable {l : FiniteLayout Q shift k}

private abbrev zeroLayout (shift : RowShift.Layout n) (K : Fin n) (a : NativeVar shift K) :=
  CellCalculusLayout.layout shift (fun _ => 0) K a.1.1

structure FluxAddress (shift : RowShift.Layout n) (K : Fin n) (a : NativeVar shift K) where
  mode : (zeroLayout shift K a).modes
  side : Fin (zeroLayout shift K a).segCount

variable {K : Fin n} {a : NativeVar shift K}

def FluxAddress.tag (f : FluxAddress shift K a) : Fin 4 :=
  CellCalculusLayout.sideTag (shift.mesh.cells K).axis f.side

def FluxAddress.radial (f : FluxAddress shift K a) : Bool := decide (f.tag.val < 2)

private def component (b : Bool) : Fin 3 := if b then 0 else 2

def FluxAddress.first (f : FluxAddress shift K a) : NativeVar shift K :=
  ⟨a.1, CellDatum.sideVelocity f.mode f.side 2 ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ _)⟩⟩

private def sideVelocityCheck {modes : Finset ℤ} {Q q segs psegs corners : ℕ}
    (a : CellDatum modes Q q segs psegs corners) (mode : modes) (side : Fin segs)
    (comp : Fin 3) (degree : Fin (q + 2)) : Bool :=
  match a with
  | .inr (.inr (.inl x)) => decide (x.1.val = mode.val ∧ x.2 = (side,comp,degree))
  | _ => false

private theorem sideVelocityCheck_iff {modes : Finset ℤ} {Q q segs psegs corners : ℕ}
    (a : CellDatum modes Q q segs psegs corners) (mode : modes) (side : Fin segs)
    (comp : Fin 3) (degree : Fin (q + 2)) :
    sideVelocityCheck a mode side comp degree = true ↔ a = CellDatum.sideVelocity mode side comp degree := by
  rcases a with a | a | ⟨aMode,aRest⟩ | a | a | a | a | a
  all_goals
    simp only [sideVelocityCheck,CellDatum.sideVelocity, Sum.inr.injEq, Sum.inl.injEq,
      Sum.inl_ne_inr, Sum.inr_ne_inl, Bool.false_eq_true, decide_eq_true_eq, Prod.mk.injEq]
  exact and_congr Subtype.ext_iff.symm Iff.rfl

def FluxAddress.correct (f : FluxAddress shift K a) : Bool :=
  decide ((f.mode : ℤ) = 0) &&
    sideVelocityCheck a.2 f.mode f.side (component f.radial) ⟨0,Nat.zero_lt_succ _⟩

def FluxAddress.check (f : FluxAddress shift K a) : Region P (Tests width) :=
  fromKernel (ss := [[]]) (static (constant (if f.correct then 1 else 0)))
    (.ret (.cons .here .nil))

theorem FluxAddress.correct_of_mem (f : FluxAddress shift K a) (v : Tensor P)
    (pass : (f.check (width := width)).Mem v (tests (fun _ => 0) 1)) :
    (f.mode : ℤ) = 0 ∧ a.2 = CellDatum.sideVelocity f.mode f.side (component f.radial) ⟨0,Nat.zero_lt_succ _⟩ := by
  rw [FluxAddress.check, kernel_mem, static_eval, CellReductionCredit.scalarAt_eval] at pass
  have h := pass.1 CellReductionCredit.scalarCoord
  change 0 < CellReductionCredit.scalarAt (constant (if f.correct then 1 else 0)) v at h
  rw [constant_eval] at h
  by_cases valid : f.correct
  · have both := Bool.and_eq_true_iff.mp valid
    exact ⟨of_decide_eq_true both.1,(sideVelocityCheck_iff ..).1 both.2⟩
  · simp [valid] at h

variable (w : Tensor Q) (D : CellLayerData k C e m) (same : l.toLayout.mesh w = D.mesh)
variable (J : Fin D.mesh.count) (b : PaperVar l w D same J)

private abbrev paperLayout :=
  ((l.decodeWithPins w D same).layouts J).layout b.1.1

private theorem layoutModes (u : Tensor (RowShift.Data shift)) (K : Fin n) (label : ℤ × ℤ) :
    (CellCalculusLayout.layout shift u K label).modes = {label.1} := rfl

private theorem layoutSides (u : Tensor (RowShift.Data shift)) (K : Fin n) (label : ℤ × ℤ) :
    (CellCalculusLayout.layout shift u K label).segCount = CellCalculusLayout.sideCount (shift.mesh.cells K).axis := rfl

private theorem layoutIndex_eq (i : Fin D.mesh.count) (x : PaperVar l w D same i) :
    let K := nativeCell l w D same i
    let a := datumEquiv l w D same i x
    (paperLayout w D same i x).modes = (zeroLayout shift K a).modes ∧
      (paperLayout w D same i x).segCount = (zeroLayout shift K a).segCount := by
  let K := nativeCell l w D same i
  let a := datumEquiv l w D same i x
  let u := l.toLayout.rowData w
  have H : paperLayout w D same i x = CellCalculusLayout.layout shift u K x.1.1 :=
    layout_eq l w D same i x.1.1
  have label : x.1.1.1 = a.1.1.1 := (congrArg Prod.fst (datum_label l w D same i x)).symm
  exact ⟨(congrArg CellLayout.modes H).trans ((layoutModes u K x.1.1).trans
    ((congrArg (fun m : ℤ => ({m} : Finset ℤ)) label).trans (layoutModes (fun _ => 0) K a.1.1).symm)),
    (congrArg CellLayout.segCount H).trans ((layoutSides u K x.1.1).trans (layoutSides (fun _ => 0) K a.1.1).symm)⟩

def FluxAddress.paperMode (f : FluxAddress shift (nativeCell l w D same J) (datumEquiv l w D same J b)) :
    (paperLayout w D same J b).modes :=
  cast (congrArg (fun s : Finset ℤ => (↥s : Type)) (layoutIndex_eq w D same J b).1.symm) f.mode

def FluxAddress.paperSide (f : FluxAddress shift (nativeCell l w D same J) (datumEquiv l w D same J b)) :
    Fin (paperLayout w D same J b).segCount :=
  Fin.cast (layoutIndex_eq w D same J b).2.symm f.side

private theorem castMode_val {M N : Finset ℤ} (h : M = N) (m : M) :
    (cast (congrArg (fun s : Finset ℤ => (↥s : Type)) h) m : N).val = m.val := by
  subst N
  rfl

theorem FluxAddress.paperMode_val (f : FluxAddress shift (nativeCell l w D same J) (datumEquiv l w D same J b)) :
    (f.paperMode w D same J b : ℤ) = f.mode :=
  castMode_val (layoutIndex_eq w D same J b).1.symm f.mode

private theorem castSegment_eq {L M : CellLayout} (h : L = M) (i : Fin M.segCount) :
    L.segment (i.cast (congrArg CellLayout.segCount h).symm) = M.segment i := by
  subst M
  rfl

private theorem layoutFace (u : Tensor (RowShift.Data shift)) (K : Fin n) (label : ℤ × ℤ)
    (i : Fin (CellCalculusLayout.sideCount (shift.mesh.cells K).axis)) :
    (CellCalculusLayout.layout shift u K label).segment (i.cast (layoutSides u K label).symm) =
      CellCalculusLayout.face ((CellCalculusLayout.mesh shift u).box K)
        CellCalculusLayout.intervalCoef (CellCalculusLayout.sideTag (shift.mesh.cells K).axis i) := rfl

set_option maxHeartbeats 600000 in
theorem FluxAddress.paperFace (f : FluxAddress shift (nativeCell l w D same J) (datumEquiv l w D same J b)) :
    (paperLayout w D same J b).segment (f.paperSide w D same J b) =
      CellCalculusLayout.face ((l.toLayout.mesh w).box (nativeCell l w D same J))
        CellCalculusLayout.intervalCoef f.tag := by
  let L := paperLayout w D same J b
  let u := l.toLayout.rowData w
  let K := nativeCell l w D same J
  let a := datumEquiv l w D same J b
  let M := CellCalculusLayout.layout shift u K b.1.1
  have H : L = M := layout_eq l w D same J b.1.1
  let j := f.side.cast (layoutSides (fun _ => 0) K a.1.1)
  let i : Fin M.segCount := j.cast (layoutSides u K b.1.1).symm
  have side : f.paperSide w D same J b = i.cast (congrArg CellLayout.segCount H).symm := by
    apply Fin.ext
    simp only [FluxAddress.paperSide, Fin.val_cast,i,j]
  have tag : CellCalculusLayout.sideTag (shift.mesh.cells K).axis j = f.tag := by
    apply Fin.ext
    simp only [CellCalculusLayout.sideTag, FluxAddress.tag, j, K, Fin.val_cast]
  have geom := (layoutFace u K b.1.1 j).trans
    (congrArg (CellCalculusLayout.face ((CellCalculusLayout.mesh shift u).box K)
      CellCalculusLayout.intervalCoef) tag)
  exact (congrArg L.segment side).trans ((castSegment_eq H i).trans geom)

theorem FluxAddress.radial_eq (f : FluxAddress shift (nativeCell l w D same J) (datumEquiv l w D same J b)) :
    ((paperLayout w D same J b).segment (f.paperSide w D same J b)).radial = f.radial := by
  rw [f.paperFace w D same J b]
  rfl


end
end AlpogeBuckmaster.Translation.TreeRowNative
