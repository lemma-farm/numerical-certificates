import Translation.AssemblyGammaNativeLowBasisMap
import Translation.AssemblyGammaNativeRangeRowAlignment
import Translation.TreeRowNativeDatumData
import Translation.CellReductionNativePivot
import Translation.AssemblyGammaNativeTensor
import Translation.AssemblyGammaNativeProjection
import Translation.CellReductionPivotArithmetic

namespace AlpogeBuckmaster.Translation.AssemblyGamma
open NumericalCertificates RealNode ComplexNode TreeCandidate.Program
open Breakdown.CertCell CellCalculus Assembly CellCalculusRecord
open Breakdown.CellCert.CellAnalysis Breakdown.CellCert.CellFormula
open AssemblyCellBlocks AssemblyCellBlocks.Packed AssemblyElimination Matrix
open AssemblyRows (rowRealMap rowMulMap rowComplexAt)
open CellReductionCredit (constant scalarAt)
open CellReductionPivot (binary entry)
open CellCalculusRecord.FiniteLayout (basisDegree)
open private strainIndex from Translation.AssemblyGammaNativeLowBasisMap
open private nativePaperRow_read from Translation.AssemblyGammaNativeRangeLink
open private layout_eq from Translation.TreeRowNative
open private metadata_eq from Translation.CellReductionNativePivot
noncomputable section
set_option maxRecDepth 2600
set_option maxHeartbeats 1000000
set_option hygiene false
set_option quotPrecheck false

variable {P : TensorTy} {shift : RowShift.Layout n} {k : ℕ}

private def paperStrainIndex {D : CellLayerData k C e m} {R : CellCalculusEntry D}
    {K : Fin D.mesh.count} (v : CellVars D R K) : Option (Label × Grad × ℕ × ℕ) :=
  v.elim
    (fun x => x.elim (fun z => z.2.elim
      (fun q => some (z.1.val, (q.2.1,q.2.2.1), q.2.2.2.1.val, q.2.2.2.2.val))
      (fun _ => none)) (fun _ => none))
    (fun _ => none)

private def strainDatumIndex (L : CellLayout) (label : Label) (d : L.Datum) :
    Option (Label × Grad × ℕ × ℕ) :=
  d.elim (fun q => some (label, (q.2.1,q.2.2.1), q.2.2.2.1.val, q.2.2.2.2.val)) (fun _ => none)

private theorem strainIndex_paper (l : FiniteLayout P shift k) (w : Tensor P)
    (D : CellLayerData k C e m) (same : l.toLayout.mesh w = D.mesh) (K : Fin D.mesh.count)
    (v : CellVars (l.withCharges w D same) (l.decodeWithPins w D same) K) :
    strainIndex l (K.cast (congrArg CellMesh.count same).symm) (l.paperRow w D same K v) =
      paperStrainIndex v := by
  rw [← nativePaperRow_eq (l := l) w D same K]
  unfold strainIndex
  erw [nativePaperRow_read (l := l) w D same K v]
  rcases v with ((a | port) | weight)
  · let J := TreeRowNative.nativeCell l w D same K
    let b := TreeRowNative.datumEquiv l w D same K a
    let L := ((l.decodeWithPins w D same).layouts K).layout a.1.1
    let U := CellCalculusLayout.layout shift (fun _ => 0) J b.1.1
    let shape := CellReductionPivot.metadata
    have label : b.1.1 = a.1.1 := TreeRowNative.datum_label l w D same K a
    have geometry : shape L = shape U := calc
      _ = shape (CellCalculusLayout.layout shift (l.toLayout.rowData w) J a.1.1) :=
        congrArg shape (layout_eq l w D same K a.1.1)
      _ = shape (CellCalculusLayout.layout shift (l.toLayout.rowData w) J b.1.1) :=
        congrArg (fun q => shape (CellCalculusLayout.layout shift (l.toLayout.rowData w) J q)) label.symm
      _ = _ := metadata_eq shift (l.toLayout.rowData w) (fun _ => 0) J b.1
    have datum : cast (congrArg CellLayout.Datum geometry) a.2 = b.2 :=
      eq_of_heq ((cast_heq _ a.2).trans (TreeRowNative.datum_data_heq l w D same K a).symm)
    have strainCast (A B : CellLayout) (h : A = B) (x : A.Datum) :
        strainDatumIndex B a.1.1 (cast (congrArg CellLayout.Datum h) x) =
          strainDatumIndex A a.1.1 x := by
      subst B
      rfl
    change strainDatumIndex (shape U) b.1.1 b.2 = strainDatumIndex (shape L) a.1.1 a.2
    calc
      _ = strainDatumIndex (shape U) a.1.1 b.2 :=
        congrArg (fun key => strainDatumIndex (shape U) key b.2) label
      _ = strainDatumIndex (shape U) a.1.1 (cast (congrArg CellLayout.Datum geometry) a.2) :=
        congrArg (strainDatumIndex (shape U) a.1.1) datum.symm
      _ = _ := strainCast _ _ geometry a.2
  · rfl
  · rfl

private theorem lowGradPoly_repr {D : CellLayerData k C e m} {R : CellCalculusEntry D}
    (K : Fin D.mesh.count) (ι : D.mesh.resolved K) (c : Grad) (v : CellVars D R K) :
    lowGradPoly K ι c v =
      match paperStrainIndex v with
      | none => 0
      | some (label, comp, j, t) =>
        if label = ι.val ∧ comp = c then fromBasis ((R.layouts K).layout ι.val).bases j t else 0 := by
  classical
  rcases v with ((⟨tag, q | q⟩ | port) | weight)
  · by_cases label : tag = ι
    · subst tag
      rcases q with ⟨mode,a,b,j,t⟩
      by_cases comp : (a,b) = c
      · subst c
        simp [lowGradPoly, CellDatum.lowStrain, paperStrainIndex, ite_and, Finset.sum_ite_irrel]
      · simp only [paperStrainIndex, Sum.elim_inl, eq_self, true_and, ite_eq_right comp]
        unfold lowGradPoly CellDatum.lowStrain
        refine Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun j' _ => Finset.sum_eq_zero fun t' _ => ?_
        apply ite_eq_right
        simp only [Sum.inl.injEq, Sigma.mk.injEq, heq_eq_eq, true_and, Prod.mk.injEq]
        rintro ⟨_,a',b',_,_⟩
        exact comp (Prod.ext a' b')
    · have different : tag.val ≠ ι.val := fun e => label (Subtype.ext e)
      simp [lowGradPoly,CellDatum.lowStrain,paperStrainIndex,label,different]
  · by_cases label : tag = ι
    · subst tag
      simp [lowGradPoly,CellDatum.lowStrain,paperStrainIndex]
    · simp [lowGradPoly,CellDatum.lowStrain,paperStrainIndex,label]
  · simp [lowGradPoly,CellDatum.lowStrain,paperStrainIndex]
  · simp [lowGradPoly,CellDatum.lowStrain,paperStrainIndex]

end
end AlpogeBuckmaster.Translation.AssemblyGamma
