import Translation.TreeRowNativeDerived

namespace AlpogeBuckmaster.Translation.TreeRowNative
open NumericalCertificates ComplexNode Breakdown.CertCell Assembly CellCalculus
open Breakdown.CellCert.CellCoordinates (SkeletonKey)
open CellCalculusRecord (FiniteLayout NativeVar)
open TreeCandidate.Program
noncomputable section

variable {n k : ℕ} {P Q : TensorTy} {shift : RowShift.Layout n}
  {l : FiniteLayout Q shift k} {p : TreeCandidate.Static.Plan l}

variable {K : Fin n} {a : NativeVar shift K} {count : ℕ}
variable {order : NativeRel shift K a ≃ Fin count} {rows : Finset (NativeRel shift K a)}

/-- Read the multiplier view selected by the exact native derived branch. -/
def Code.derivedWeight {c : Code p K a} (m : c.Sources P) (tag : c = .derived count order rows) :
    Values P (CVec count) :=
  cast (congrArg (fun t : Code p K a => t.Sources P) tag) m

private theorem Code.derived_of_tag {c : Code p K a} (m : c.Sources P) (v : Tensor P)
    {D : CellLayerData k C nE nM} {R : CellCalculusEntry D} {T : TreeEntry D R} {J : Fin D.mesh.count}
    (b : CellVar D.mesh J (R.layouts J))
    (datum : NativeVar shift K ≃ CellVar D.mesh J (R.layouts J))
    (rel : NativeRel shift K a ≃ ((R.layouts J).layout b.1.1).RelIndex)
    (dictionary : Fin p.keys → SkeletonKey) (part : Fin p.slaved ≃ T.Slaved)
    (tag : c = .derived count order rows) :
    c.decode m v b datum rel dictionary part =
      .derived (rows.map rel.toEmbedding) (fun ρ => read (Code.derivedWeight m tag) v (vecCoord (order (rel.symm ρ)))) := by
  subst c
  rfl

/-- The actual paper reason uses the selected relation rows and the same packed multiplier addresses. -/
theorem Plan.derivedReason (z : Plan p) (w : Tensor Q) (m : Sources z P) (v : Tensor P)
    (D : CellLayerData k C nE nM) (same : l.toLayout.mesh w = D.mesh)
    (keys : p.KeyValues) (d : TreeCandidate.Tables (p.realize w D same keys))
    (J : Fin D.mesh.count) (b : PaperVar l w D same J)
    (count : ℕ)
    (order : NativeRel shift (nativeCell l w D same J) (datumEquiv l w D same J b) ≃ Fin count)
    (rows : Finset (NativeRel shift (nativeCell l w D same J) (datumEquiv l w D same J b)))
    (tag : z.reason (nativeCell l w D same J) (datumEquiv l w D same J b) = .derived count order rows) :
    (z.decode w D same m v keys d).reason J b =
      .derived (rows.map (relationEquiv l w D same J b).toEmbedding)
        (fun ρ => read (Code.derivedWeight (m _ _) tag) v
          (vecCoord (order ((relationEquiv l w D same J b).symm ρ)))) :=
  Code.derived_of_tag (T := TreeCandidate.decode _ d) (m _ _) v b (datumEquiv l w D same J).symm
    (relationEquiv l w D same J b) keys.dictionary (Equiv.refl (Fin p.slaved)) tag

end
end AlpogeBuckmaster.Translation.TreeRowNative
