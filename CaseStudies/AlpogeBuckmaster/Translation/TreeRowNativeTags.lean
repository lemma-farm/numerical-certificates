import Translation.TreeRowNative

namespace AlpogeBuckmaster.Translation.TreeRowNative
open NumericalCertificates Breakdown.CertCell Assembly CellCalculus
open Breakdown.CellCert.CellCoordinates (SkeletonKey keyOf)
open TreeRowReason (EvaluationChoice)
open CellCalculusRecord (FiniteLayout NativeVar)
noncomputable section

variable {n k : ℕ} {P Q : TensorTy} {shift : RowShift.Layout n}
  {l : FiniteLayout Q shift k} {p : TreeCandidate.Static.Plan l}
variable {K : Fin n} {a : NativeVar shift K}
variable {D : CellLayerData k C nE nM} {R : CellCalculusEntry D} {T : TreeEntry D R}
variable {L : Fin D.mesh.count} (b : CellVar D.mesh L (R.layouts L))
variable (datum : NativeVar shift K ≃ CellVar D.mesh L (R.layouts L))
  (rel : NativeRel shift K a ≃ ((R.layouts L).layout b.1.1).RelIndex)
  (dictionary : Fin p.keys → SkeletonKey) (part : Fin p.slaved ≃ T.Slaved)

theorem Code.key_of_tag (c : Code p K a) (m : c.Sources P) (v : Tensor P)
    (choice : EvaluationChoice) (parts : Parts p.slaved) (tag : c = .key choice parts) :
    c.decode m v b datum rel dictionary part =
      .key (choice.decode b.1.1 (keyOf ((R.layouts L).layout b.1.1) b.2))
        (parts.1.map part) (parts.2.map part) := by
  subst c
  rfl

theorem Code.leaf_of_tag (c : Code p K a) (m : c.Sources P) (v : Tensor P)
    (conj : Bool) (source : NativeVar shift K) (parts : Parts p.slaved)
    (tag : c = .leaf conj source parts) :
    c.decode m v b datum rel dictionary part =
      .leaf conj (datum source) (parts.1.map part) (parts.2.map part) := by
  subst c
  rfl

theorem Code.unused_of_tag (c : Code p K a) (m : c.Sources P) (v : Tensor P)
    (tag : c = .unused) :
    c.decode m v b datum rel dictionary part = .unused := by
  subst c
  rfl

private theorem option_map_refl (f : Option A) : f.map (Equiv.refl A) = f := by
  cases f <;> rfl

variable (z : Plan p) (w : Tensor Q) (m : Sources z P) (v : Tensor P)
    (D : CellLayerData k C nE nM) (same : l.toLayout.mesh w = D.mesh)
    (keys : p.KeyValues) (d : TreeCandidate.Tables (p.realize w D same keys))
    (J : Fin D.mesh.count) (x : PaperVar l w D same J)

theorem Plan.keyReason (choice : EvaluationChoice) (parts : Parts p.slaved)
    (tag : z.reason (nativeCell l w D same J) (datumEquiv l w D same J x) = .key choice parts) :
    (z.decode w D same m v keys d).reason J x =
      .key (choice.decode x.1.1 (keyOf (((l.decodeWithPins w D same).layouts J).layout x.1.1) x.2))
        parts.1 parts.2 := by
  let i := nativeCell l w D same J
  let e := datumEquiv l w D same J
  have h := Code.key_of_tag (T := TreeCandidate.decode _ d) x e.symm (relationEquiv l w D same J x) keys.dictionary
    (Equiv.refl (Fin p.slaved)) (z.reason i (e x)) (m i (e x)) v choice parts tag
  exact h.trans (congrArg₂ (fun re im => (.key
    (choice.decode x.1.1 (keyOf (((l.decodeWithPins w D same).layouts J).layout x.1.1) x.2)) re im :
      RowReason (TreeCandidate.decode _ d) J x)) (option_map_refl parts.1) (option_map_refl parts.2))

theorem Plan.leafReason (conj : Bool) (source : PaperVar l w D same J) (parts : Parts p.slaved)
    (tag : z.reason (nativeCell l w D same J) (datumEquiv l w D same J x) =
      .leaf conj (datumEquiv l w D same J source) parts) :
    (z.decode w D same m v keys d).reason J x = .leaf conj source parts.1 parts.2 := by
  let i := nativeCell l w D same J
  let e := datumEquiv l w D same J
  have h := Code.leaf_of_tag (T := TreeCandidate.decode _ d) x e.symm (relationEquiv l w D same J x) keys.dictionary
    (Equiv.refl (Fin p.slaved)) (z.reason i (e x)) (m i (e x)) v conj (e source) parts tag
  have partsEq : (parts.1.map (Equiv.refl (Fin p.slaved)),parts.2.map (Equiv.refl (Fin p.slaved))) = parts :=
    Prod.ext (option_map_refl parts.1) (option_map_refl parts.2)
  exact h.trans (congrArg₂ (fun s (parts : Parts p.slaved) => (.leaf conj s parts.1 parts.2 :
    RowReason (TreeCandidate.decode _ d) J x)) (e.symm_apply_apply source) partsEq)

theorem Plan.unusedReason
    (tag : z.reason (nativeCell l w D same J) (datumEquiv l w D same J x) = .unused) :
    (z.decode w D same m v keys d).reason J x = .unused := by
  let i := nativeCell l w D same J
  let e := datumEquiv l w D same J
  exact Code.unused_of_tag (T := TreeCandidate.decode _ d) x e.symm (relationEquiv l w D same J x) keys.dictionary
    (Equiv.refl (Fin p.slaved)) (z.reason i (e x)) (m i (e x)) v tag

end
end AlpogeBuckmaster.Translation.TreeRowNative
