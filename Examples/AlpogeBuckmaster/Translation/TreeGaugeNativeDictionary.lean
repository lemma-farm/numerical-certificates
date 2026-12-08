import Translation.TreeCandidateNativeDatum
import Translation.TreeCandidateKeyDictionary
import Translation.TreeGaugeDirections
import Translation.TreeGaugeNativeDictionarySchedule

namespace AlpogeBuckmaster.Translation.TreeGaugePhysical
open NumericalCertificates RealNode Breakdown.CertCell
open TreeCandidate TreeCandidate.Static TreeCandidate.Program
open CellCalculusRecord (FiniteLayout NativeVar)
open private datumAddress from Translation.TreeGaugeNativeLayout
open private cellAddress from Translation.TreeGaugeDirections
open private identityView from Translation.TreeGaugeNativeDictionarySchedule
noncomputable section

variable {shift : RowShift.Layout n} {l : FiniteLayout P shift k}
  {p : Static.Plan l} {q : KeyTable P shift p.keys} (a : NativeLayout p q)

def NativeLayout.geometryWitness (tree : Values P p.Data) (v : (a.withDictionary tree).witness) :
    (a.certificateUsing (datumKeyColumn l) tree).witness :=
  subWitness v (fun _ h => List.mem_append_left _ h)

def NativeLayout.dictionaryWitness (tree : Values P p.Data) (v : (a.withDictionary tree).witness) :
    (q.dictionaryCertificate l identityView a.address p.width).witness :=
  subWitness v (fun _ h => List.mem_append_right _ h)

variable (tree : Values P p.Data) (v : (a.withDictionary tree).witness)
    (D : CellLayerData k C e m) (same : l.toLayout.mesh v.val = D.mesh)

theorem NativeLayout.dictionary_unique :
    Function.Injective (fun i => (q.dictionary i).read l v.val D same) :=
  q.dictionary_injective l identityView (a.dictionaryWitness tree v) D same

theorem NativeLayout.dictionary_key (K : Fin n) (b : NativeVar shift K) :
    (q.dictionary (a.address K b)).read l v.val D same =
      TreeGauge.rowKey (l.decodeWithPins v.val D same) (paperDatum l v.val D same K b) :=
  q.native_key_eq l identityView (a.dictionaryWitness tree v) D same K b

private theorem datumAddress_links (K : Fin D.mesh.count) (d : TreeRowNative.PaperVar l v.val D same K) :
    let b := (datumAddress a) (TreeRowNative.nativeCell l v.val D same K)
      (TreeRowNative.datumEquiv l v.val D same K d)
    let address := cellAddress (R := l.decodeWithPins v.val D same) K (.inl (.inl d))
    b.1 = address.1 ∧ addressKey (q.values l v.val p D same).dictionary b = address.2 := by
  intro b
  refine ⟨TreeRowNative.datum_label l v.val D same K d, ?_⟩
  let K' := TreeRowNative.nativeCell l v.val D same K
  let d' := TreeRowNative.datumEquiv l v.val D same K d
  exact (a.dictionary_key tree v D same K' d').trans
    (congrArg (TreeGauge.rowKey (l.decodeWithPins v.val D same)) (paperDatum_at_native l v.val D same K d))

end
end AlpogeBuckmaster.Translation.TreeGaugePhysical
