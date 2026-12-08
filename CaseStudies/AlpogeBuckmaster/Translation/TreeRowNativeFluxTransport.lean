import Translation.TreeRowNativeFluxAddress
import Translation.TreeRowNativeConstructorCast

namespace AlpogeBuckmaster.Translation.TreeRowNative

open NumericalCertificates RealNode Breakdown.CertCell CellCalculus
open Breakdown.CellCert.CellFormula
open CellCalculusRecord (FiniteLayout NativeVar)
open private datumType_eq layout_eq from Translation.TreeRowNative
open private datum_eq from Translation.CellCalculusRecordCore
open private component paperLayout zeroLayout layoutIndex_eq from Translation.TreeRowNativeFluxAddress
noncomputable section

variable {n k : ℕ} {Q : TensorTy} {shift : RowShift.Layout n}
variable {l : FiniteLayout Q shift k}
variable (w : Tensor Q) (D : CellLayerData k C e m) (same : l.toLayout.mesh w = D.mesh)
variable (J : Fin D.mesh.count) (b : PaperVar l w D same J)

private theorem resolved_transport {M : CellMesh} (D : CellLayerData k C e m) (same : M = D.mesh)
    (K : Fin D.mesh.count) :
    D.mesh.resolved K = M.resolved (K.cast (congrArg CellMesh.count same).symm) := by
  subst M
  rfl

private theorem resolved_native (w : Tensor Q) (K : Fin n) :
    (l.toLayout.mesh w).resolved K = (shift.mesh.cells K).resolved := rfl

private theorem castSet_val {A : Type} {I J : Finset A} (h : I = J) (i : I) :
    (cast (congrArg (fun s : Finset A => (↥s : Type)) h) i : J).val = i.val := by
  subst J
  rfl

private theorem layoutDimensions (u v : Tensor (RowShift.Data shift)) (K : Fin n) (ι : ℤ × ℤ) :
    let A := CellCalculusLayout.layout shift u K ι
    let B := CellCalculusLayout.layout shift v K ι
    A.degCoef = B.degCoef ∧ A.degSide = B.degSide ∧ A.presCount = B.presCount ∧ A.cornerCount = B.cornerCount := by
  simp [CellCalculusLayout.layout, CellCalculusLayout.modeLayout, CellCalculusLayout.mesh, CellMesh.decodeMesh]

set_option maxHeartbeats 650000 in
private theorem FluxAddress.velocity_transport
    (f : FluxAddress shift (nativeCell l w D same J) (datumEquiv l w D same J b))
    (comp : Fin 3) (degree : ℕ) (hd : degree < (paperLayout w D same J b).degSide + 2)
    (hn : degree < (zeroLayout shift (nativeCell l w D same J) (datumEquiv l w D same J b)).degSide + 2) :
    datumEquiv l w D same J
      ⟨b.1,CellDatum.sideVelocity (f.paperMode w D same J b) (f.paperSide w D same J b) comp ⟨degree,hd⟩⟩ =
      ⟨(datumEquiv l w D same J b).1, CellDatum.sideVelocity f.mode f.side comp ⟨degree,hn⟩⟩ := by
  let K := nativeCell l w D same J
  let a := datumEquiv l w D same J b
  let s := l.toLayout.rowData w
  let t : Tensor (RowShift.Data shift) := fun _ => 0
  let F (x : D.mesh.resolved J) := (((l.decodeWithPins w D same).layouts J).layout x.val).Datum
  let G (x : (shift.mesh.cells K).resolved) := (CellCalculusLayout.layout shift t K x.val).Datum
  let resolved := (resolved_transport D same J).trans (resolved_native (l := l) w K)
  let address := congrArg (fun r : Finset (ℤ × ℤ) => (↥r : Type)) resolved
  have families (x : D.mesh.resolved J) : F x = G (cast address x) :=
    (congrArg CellLayout.Datum (layout_eq l w D same J x.val)).trans
      ((datum_eq shift s t K x.val).trans (congrArg
        (fun ι : ℤ × ℤ => (CellCalculusLayout.layout shift t K ι).Datum) (castSet_val resolved x).symm))
  have H : paperLayout w D same J b = CellCalculusLayout.layout shift s K a.1.val :=
    (layout_eq l w D same J b.1.val).trans
      (congrArg (CellCalculusLayout.layout shift s K) (datum_label l w D same J b).symm)
  let dims := layoutDimensions s t K a.1.val
  let modes := (layoutIndex_eq w D same J b).1
  let segments := (layoutIndex_eq w D same J b).2
  have data : F b.1 = G a.1 :=
    (congrArg CellLayout.Datum H).trans (datum_eq shift s t K a.1.val)
  have eq := castSigma_replace address families (datumType_eq l w D same J) b data
    (CellDatum.sideVelocity (f.paperMode w D same J b) (f.paperSide w D same J b) comp ⟨degree,hd⟩)
  exact eq.trans (congrArg (Sigma.mk a.1)
    (cast_sideVelocity modes ((congrArg CellLayout.degCoef H).trans dims.1)
      ((congrArg CellLayout.degSide H).trans dims.2.1) segments
      ((congrArg CellLayout.presCount H).trans dims.2.2.1)
      ((congrArg CellLayout.cornerCount H).trans dims.2.2.2) data f.mode f.side comp degree hd hn))

theorem FluxAddress.paperFirst (f : FluxAddress shift (nativeCell l w D same J) (datumEquiv l w D same J b)) :
    datumEquiv l w D same J
        ⟨b.1, CellDatum.sideVelocity (f.paperMode w D same J b) (f.paperSide w D same J b) 2 ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ _)⟩⟩ =
      f.first :=
  f.velocity_transport w D same J b 2 1 (Nat.succ_lt_succ (Nat.zero_lt_succ _)) (Nat.succ_lt_succ (Nat.zero_lt_succ _))

theorem FluxAddress.paperDatum (f : FluxAddress shift (nativeCell l w D same J) (datumEquiv l w D same J b))
    (h : (datumEquiv l w D same J b).2 =
      CellDatum.sideVelocity f.mode f.side (component f.radial) ⟨0,Nat.zero_lt_succ _⟩) :
    b.2 = CellDatum.sideVelocity (f.paperMode w D same J b) (f.paperSide w D same J b)
      (component f.radial) ⟨0,Nat.zero_lt_succ _⟩ := by
  have eq : b = ⟨b.1, CellDatum.sideVelocity (f.paperMode w D same J b)
      (f.paperSide w D same J b) (component f.radial) ⟨0,Nat.zero_lt_succ _⟩⟩ := by
    apply (datumEquiv l w D same J).injective
    rw [f.velocity_transport w D same J b (component f.radial) 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)]
    exact congrArg (Sigma.mk (datumEquiv l w D same J b).1) h
  exact eq_of_heq (Sigma.mk.inj_iff.mp eq).2

end
end AlpogeBuckmaster.Translation.TreeRowNative
