import Translation.AssemblyEliminationScalarProgram
import Translation.AssemblyGammaNativeProgram
import Translation.CellLeafBasisCandidate

namespace AlpogeBuckmaster.Translation.AssemblyGamma
open NumericalCertificates RealNode ComplexNode
open Breakdown.CertCell CellCalculus Assembly CellCalculusRecord
open Breakdown.CellCert.CellAnalysis Breakdown.CellCert.CellFormula
open TreeCandidate.Program
open private meshAt from Translation.CellLeafBasisCandidate
open private axis_eq from Translation.CellCalculusLayout
open private mesh_band_cast from Translation.AssemblyEliminationScalarProgram
open private selfGram from Translation.AssemblyGammaNativeProgram
noncomputable section
set_option hygiene false
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option maxRecDepth 2200

variable {P : TensorTy} {shift : RowShift.Layout n} {k : ℕ}

abbrev projectionDegree (s : RowShift.Layout n) (K : Fin n) (ι : Label) :=
  ((s.mesh.cells K).degree ι).2

abbrev NativeProjections (P : TensorTy) (s : RowShift.Layout n) (k : ℕ) :=
  ∀ (K : Fin n) (ι : (s.mesh.cells K).resolved),
    Values P (ProjectionCoefficients k (projectionDegree s K ι.val))

section
variable (l : FiniteLayout P shift k) (w : Tensor P) (D : CellLayerData k C e m)
  (same : l.toLayout.mesh w = D.mesh) (K : Fin D.mesh.count)
local notation "K'" => K.cast (congrArg CellMesh.count same).symm
local notation "R" => l.decodeWithPins w D same

theorem resolved_at_native : D.mesh.resolved K = (shift.mesh.cells K').resolved :=
  (meshAt same.symm K).2

theorem band_at_native : D.mesh.band K = (shift.mesh.cells K').band :=
  (mesh_band_cast same K).symm

theorem axis_at_native (v : (RowShift.certificate shift).witness) (h : v.val = l.toLayout.rowData w) :
    (shift.mesh.cells K').axis = decide ((D.mesh.box K).r₁ = 0) := by
  have hb := congrArg CellBox.r₁ (meshAt same.symm K).1
  rw [hb]
  change (shift.mesh.cells K').axis = decide (((CellCalculusLayout.mesh shift (l.toLayout.rowData w)).box K').r₁ = 0)
  have proof := axis_eq shift v K'
  rw [h] at proof
  cases ha : (shift.mesh.cells K').axis <;>
    simp only [ha, Bool.false_eq_true, Bool.true_eq, iff_false, iff_true] at proof <;>
    simp [ha, proof] <;> exact proof

theorem projectionDegree_eq (ι : Label) :
    (((R).layouts K).layout ι).degCoef = projectionDegree shift K' ι :=
  congrArg (fun t : CellModeLayouts => (t.layout ι).degCoef)
    ((l.fields w D same).toPaper_at (l.withCharges w D same) same K).1

def NativeProjections.views (pr : NativeProjections P shift k) : ProjectionViews P R where
  coefficients J ι :=
    (projectionDegree_eq l w D same J ι.val).symm ▸ pr
      (J.cast (congrArg CellMesh.count same).symm)
      ⟨ι.val, Eq.mp (congrArg (ι.val ∈ ·) (resolved_at_native l w D same J)) ι.property⟩

end

def nativeTail (l : FiniteLayout P shift k) (K : Fin n) (label : l.pairLabels)
    (pr : NativeProjections P shift k) (ι : (shift.mesh.cells K).resolved) :
    Values P (PolyColumns 9 (k+k) (max (l.pairDegree+1) (projectionDegree shift K ι.val))) :=
  ((pairColumnMap l K label).pairMaps (pr K ι)).pipeMaps
    (tailColumns 9 (k+k) _ _ (!(shift.mesh.cells K).axis))

def nativeNormal (l : FiniteLayout P shift k) (K : Fin n) (label : l.pairLabels)
    (pr : NativeProjections P shift k) (ι : (shift.mesh.cells K).resolved) :
    Values P (ProjectionCoefficients k (projectionDegree shift K ι.val)) :=
  ((nativeTail l K label pr ι).pairMaps (l.toLayout.endpoints K)).pipeMaps
    (normalMoments 9 (k+k) _ _ (shift.mesh.cells K).axis)

def nativeResolved (l : FiniteLayout P shift k) (K : Fin n) (label : l.pairLabels)
    (pr : NativeProjections P shift k) (ι : (shift.mesh.cells K).resolved) :
    Values P (CMat (k+k) (k+k)) :=
  selfGram (nativeTail l K label pr ι) (l.toLayout.endpoints K) (shift.mesh.cells K).axis

private theorem resolved_cast {d d' : ℕ} (h : d = d') (l : FiniteLayout P shift k) (K : Fin n)
    (label : l.pairLabels) (p : Values P (ProjectionCoefficients k d)) (axis : Bool) :
    let tail  := fun {deg} (pr : Values P (ProjectionCoefficients k deg)) =>
      ((pairColumnMap l K label).pairMaps pr).pipeMaps (tailColumns 9 (k+k) _ _ (!axis))
    selfGram (tail p) (l.toLayout.endpoints K) axis =
      selfGram (tail (h ▸ p : Values P (ProjectionCoefficients k d'))) (l.toLayout.endpoints K) axis := by
  subst d'
  rfl

private theorem normal_cast {d d' : ℕ} (h : d = d') (l : FiniteLayout P shift k) (K : Fin n)
    (label : l.pairLabels) (p : Values P (ProjectionCoefficients k d)) (axis : Bool) :
    let normal := fun {deg} (pr : Values P (ProjectionCoefficients k deg)) =>
      ((((pairColumnMap l K label).pairMaps pr).pipeMaps
        (tailColumns 9 (k+k) _ _ (!axis))).pairMaps (l.toLayout.endpoints K)).pipeMaps
          (normalMoments 9 (k+k) _ deg axis)
    (h ▸ normal p : Values P (ProjectionCoefficients k d')) =
      normal (h ▸ p : Values P (ProjectionCoefficients k d')) := by
  subst d'
  rfl

section
variable (l : FiniteLayout P shift k) (w : Tensor P) (D : CellLayerData k C e m)
  (same : l.toLayout.mesh w = D.mesh) (K : Fin D.mesh.count)
local notation "K'" => K.cast (congrArg CellMesh.count same).symm
local notation "R" => l.decodeWithPins w D same
variable (pr : NativeProjections P shift k) (ι : D.mesh.resolved K) (hi : ι.val ∈ l.pairLabels)
local notation "hdeg" => (projectionDegree_eq l w D same K ι.val).symm
local notation "nativeLabel" =>
  (⟨ι.val, Eq.mp (congrArg (ι.val ∈ ·) (resolved_at_native l w D same K)) ι.property⟩ :
    (shift.mesh.cells K').resolved)

theorem nativeResolved_eq :
    nativeResolved l K' ⟨ι.val, hi⟩ pr nativeLabel =
      gammaResolvedMap l K' ⟨ι.val,hi⟩ (pr.views l w D same) K ι (shift.mesh.cells K').axis :=
  resolved_cast hdeg l K' ⟨ι.val,hi⟩ (pr K' nativeLabel) _

theorem nativeNormal_eq :
    (hdeg ▸ nativeNormal l K' ⟨ι.val,hi⟩ pr nativeLabel :
      Values P (ProjectionCoefficients k (((R).layouts K).layout ι.val).degCoef)) =
      gammaNormalMap l K' ⟨ι.val,hi⟩ (pr.views l w D same) K ι (shift.mesh.cells K').axis :=
  normal_cast hdeg l K' ⟨ι.val,hi⟩ (pr K' nativeLabel) _

end
end
end AlpogeBuckmaster.Translation.AssemblyGamma
