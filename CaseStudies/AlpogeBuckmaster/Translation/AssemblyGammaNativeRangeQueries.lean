import Translation.AssemblyGammaNativeRangeInputs
import Translation.TreeGaugeFaceInputs
import Translation.TreeRowNativeFace

namespace AlpogeBuckmaster.Translation.AssemblyGamma

open NumericalCertificates RealNode TreeCandidate.Program
open Breakdown.CertCell Breakdown.CellCert.CellFormula
open CellCalculusRecord (FiniteLayout NativeVar)
open TreeGaugePhysical (Queries FaceRow Address addressKey decodedFace)
open Breakdown.CellCert.CellAnalysis (IsCellBox)
open Breakdown.CellCert.CellCoordinates (SkeletonKey)
open EnergyLeaf (BasisCoefficients)

noncomputable section

variable {shift : RowShift.Layout n} {l : FiniteLayout Q shift k}
variable {p : TreeCandidate.Static.Plan l} {P : TensorTy}

/-- A single embedding row identifies its actual pressure face, if present. -/
def pressureTag (l : FiniteLayout Q shift k) (r : Fin l.embeddingCount) :
    Option (Fin 4 × ℕ × ℤ) :=
  let a := l.embeddingRow.symm r
  match a.2 with
  | .inl (.inl ⟨_,.inr (.inr (.inr (.inr (.inl ⟨m,s,d⟩))))⟩) =>
    some (CellCalculusLayout.sideTag (shift.mesh.cells a.1).axis s, d.val, m)
  | _ => none

private def rowAddress (l : FiniteLayout Q shift k)
    (key : ∀ K, NativeVar shift K → Option (Fin keys))
    (a : Σ K : Fin n, CellCalculusRecord.Native shift l.ports k K) : Address keys :=
  match a.2 with
  | .inl (.inl d) => (d.1.val, key a.1 d)
  | _ => (0, none)

private def embeddingKey (l : FiniteLayout Q shift k)
    (key : ∀ K, NativeVar shift K → Option (Fin keys))
    (r : Fin l.embeddingCount) : Address keys :=
  rowAddress l key (l.embeddingRow.symm r)

def nativePressureFace (l : FiniteLayout Q shift k) (cell : Values P Q)
    (basis : Fin n → Fin 4 → Values P (BasisCoefficients degree))
    (r : Fin l.embeddingCount) : Option (FaceRow P (degree + 1)) :=
  (pressureTag l r).bind fun ⟨tag,d,_⟩ =>
    if hd : d < degree + 1 then
      let K := (l.embeddingRow.symm r).1
      some {
        walls := cell.pipeMaps (l.toLayout.endpoints K)
        tag := tag
        basisDegree := degree
        degree := ⟨d,hd⟩
        fits := hd
        basis := basis K tag }
    else none

/-- Compile queries from signed-tree row addresses, cell walls and the checked
side bases. Non-pressure rows use the same private fallback as the tree. -/
def nativeRangeQueries (p : TreeCandidate.Static.Plan l) (tree : Values P p.Data)
    (cell : Values P Q) (key : ∀ K, NativeVar shift K → Option (Fin p.keys))
    (basis : Fin n → Fin 4 → Values P (BasisCoefficients degree)) :
    Queries P l.embeddingCount (degree + 1) p.keys :=
  let face := nativePressureFace l cell basis
  {
    input := TreeGaugePhysical.faceInputs tree face
    address := embeddingKey l key
    active := fun r => ((pressureTag l r).map fun t => decide (t.2.2 = 0)).getD false
    radial := fun r => ((face r).map FaceRow.radial).getD false }

theorem nativeRangeQueries_address (p : TreeCandidate.Static.Plan l) (tree : Values P p.Data)
    (cell : Values P Q) (key : ∀ K, NativeVar shift K → Option (Fin p.keys))
    (basis : Fin n → Fin 4 → Values P (BasisCoefficients degree))
    (K : Fin n) (a : CellCalculusRecord.Native shift l.ports k K) :
    (nativeRangeQueries p tree cell key basis).address (l.embeddingRow ⟨K,a⟩) =
      rowAddress l key ⟨K,a⟩ :=
  congrArg (rowAddress l key) (l.embeddingRow.symm_apply_apply ⟨K,a⟩)

/-- A checked side basis and the dictionary's exact face identity certify the
pressure queries used by both range operands. -/
theorem nativeRangeQueries_matches (p : TreeCandidate.Static.Plan l) (tree : Values P p.Data)
    (cell : Values P Q) (key : ∀ K, NativeVar shift K → Option (Fin p.keys))
    (basis : Fin n → Fin 4 → Values P (BasisCoefficients degree)) (w : Tensor P)
    (dictionary : Fin p.keys → SkeletonKey)
    (valid : ∀ K, IsCellBox ((l.toLayout.mesh (read cell w)).box K))
    (basisCheck : ∀ r a, nativePressureFace l cell basis r = some a →
      let box := (l.toLayout.mesh (read cell w)).box (l.embeddingRow.symm r).1
      CellBasis.Checked (read a.basis w) 0 (a.face box).lo (a.face box).hi)
    (faceKey : ∀ r,
      decodedFace (nativePressureFace l cell basis r)
        ((l.toLayout.mesh (read cell w)).box (l.embeddingRow.symm r).1) =
      TreeGauge.PressureFace.ofKey (addressKey dictionary (embeddingKey l key r)))
    (active : ∀ r, ((pressureTag l r).map fun t => decide (t.2.2 = 0)).getD false =
      TreeGauge.pressureZero (addressKey dictionary (embeddingKey l key r))) :
    (nativeRangeQueries p tree cell key basis).Matches w dictionary := by
  let f := nativePressureFace l cell basis
  let box r := (l.toLayout.mesh (read cell w)).box (l.embeddingRow.symm r).1
  refine ⟨?_, active, ?_⟩
  · apply TreeGaugePhysical.faceInputs_matchesKeys tree f box w (Nat.succ_pos degree)
      (fun r => valid (l.embeddingRow.symm r).1) ?_ basisCheck _ faceKey
    intro r a ha
    change nativePressureFace l cell basis r = some a at ha
    unfold nativePressureFace at ha
    cases h : pressureTag l r with
    | none => simp [h] at ha
    | some x =>
      rcases x with ⟨tag,d,m⟩
      simp only [h, Option.bind_some] at ha
      split_ifs at ha
      rename_i hd
      simp only [Option.some.injEq] at ha
      subst a
      rw [TensorMap.pipeMaps_eval, readTuple, l.toLayout.endpoints_eq]
      rfl
  · intro r
    change ((f r).map FaceRow.radial).getD false =
      (TreeGauge.PressureFace.ofKey (addressKey dictionary (embeddingKey l key r))).radial
    rw [← faceKey r]
    change ((f r).map FaceRow.radial).getD false = (decodedFace (f r) (box r)).radial
    cases f r <;> simp [decodedFace, FaceRow.radial, FaceRow.pressure, FaceRow.face,
      CellCalculusLayout.face, TreeGauge.PressureFace.ofKey]


open InstanceData.Reduction.Native (Sources InputLayout)

/-- The range program on the original reduction payload uses the installed
tree and row-reason plans and the selected side basis views. -/
def nativeRangeFromBasis (s : InstanceData.Reduction.Layout n width c e m) (a : Sources s P)
    (v : InputLayout s a)
    (key : ∀ K, NativeVar (InstanceData.Reduction.rowLayout s).rowShift K → Option (Fin v.tree.keys))
    (basis : Fin n → Fin 4 → Values P (BasisCoefficients degree))
    (K : Fin n) :=
  nativeInputRange s a v (nativeRangeQueries v.tree v.treeInput (.ret (.cons .here .nil)) key basis) K


end
end AlpogeBuckmaster.Translation.AssemblyGamma
