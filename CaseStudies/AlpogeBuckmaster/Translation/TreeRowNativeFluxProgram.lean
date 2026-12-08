import Translation.TreeRowNativeReasonData
import Translation.TreeRowNativeFluxSound
import Translation.TreeRowNativeFluxEndpoints

namespace AlpogeBuckmaster.Translation.TreeRowNative

open NumericalCertificates
open TreeCandidate.Program TreeCandidate.Static
open CellCalculusRecord (FiniteLayout NativeVar)
noncomputable section

variable {shift : RowShift.Layout n} {l : FiniteLayout Q shift k}
variable {p : TreeCandidate.Static.Plan l}

variable {P : TensorTy} {K : Fin n} {a : NativeVar shift K}

private def FluxPlan.atPart (f : FluxPlan p P K a) (i : Fin 2) (imag : Bool) : Option (Fin p.slaved) :=
  if imag then (f.ends i).2 else (f.ends i).1

private def FluxPlan.partRegions (f : FluxPlan p P K a) (columns : Fin p.keys → KeyColumns P)
    (cell : Values P Q) (i : Fin 2) (imag : Bool) : List (Region P (Tests p.width)) :=
  let partCode := f.part i imag
  let cols := columns partCode.id
  streamRegions cols (faceOn (l := l) cell K f.face.tag) f.face.radial i ++
    partCode.regions cols f.label imag (f.atPart i imag)

/-- Include the face basis, denominator, availability, physical endpoints, and equality of the whole row. -/
def FluxPlan.regions (f : FluxPlan p P K a) (z : Plan p) (columns : Fin p.keys → KeyColumns P)
    (cell : Values P Q) (tree : Values P p.Data) : List (Region P (Tests p.width)) :=
  let walls := faceOn (l := l) cell K f.face.tag
  [f.face.check,fluxDenominatorRegion f.face.radial walls f.basis,
    f.face.rowRegion cell tree f.basis f.conjugate f.ends] ++
  (if f.face.radial then [] else [z.availabilityRegion tree K a (fun _ : Fin 1 => f.face.first)]) ++
  faceBasisRegions walls f.basis ++
  (List.finRange 2).flatMap (fun i => f.partRegions columns cell i false ++ f.partRegions columns cell i true)

end
end AlpogeBuckmaster.Translation.TreeRowNative
