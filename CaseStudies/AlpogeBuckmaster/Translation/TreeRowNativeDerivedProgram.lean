import Translation.TreeRowNativeDerivedTags
import Translation.TreeRowNativeRelationSources

namespace AlpogeBuckmaster.Translation.TreeRowNative

open NumericalCertificates
open TreeCandidate.Program
open CellCalculusRecord (FiniteLayout NativeVar NativePivotBases)
noncomputable section

variable {shift : RowShift.Layout n} {P : TensorTy} {l : FiniteLayout P shift k}
  {p : TreeCandidate.Static.Plan l}

private abbrev datumOrder {K : Fin n} (a : NativeVar shift K) :=
  Fintype.equivFin (CellCalculusLayout.layout shift (fun _ => 0) K a.1.1).Datum

variable (z : Plan p) (tree : Values P p.Data) (inputs : Sources z P)
  (basis : NativePivotBases P shift)

private def derivedMaps {K : Fin n} {a : NativeVar shift K} {r : ℕ}
    (order : NativeRel shift K a ≃ Fin r) (used : Finset (NativeRel shift K a))
    (tag : z.reason K a = .derived r order used) :=
  let datum := datumOrder a
  DerivedMaps.forRow z tree K a order datum used (Code.derivedWeight (inputs K a) tag)
    (l.toLayout.nativeRelationMatrix basis K a.1 order.symm datum.symm)

/-- The selected relation and multiplier use the native axes of the installed cell. -/
def Plan.derivedRegions {K : Fin n} {a : NativeVar shift K} {r : ℕ}
    (order : NativeRel shift K a ≃ Fin r) (used : Finset (NativeRel shift K a))
    (tag : z.reason K a = .derived r order used) :
    List (Region P (Tests p.width)) :=
  (derivedMaps z tree inputs basis order used tag).regions tree

end
end AlpogeBuckmaster.Translation.TreeRowNative
