import Translation.CellReductionNativePivotChecks
import Translation.CellReductionInstalledRowWitness

namespace AlpogeBuckmaster.Translation.CellReduction
open NumericalCertificates ComplexNode CellCalculusRecord
noncomputable section

variable {n width c e m extra : ℕ} {s : InstanceData.Reduction.Layout n width c e m}
local notation "P" => Data s extra
local notation "S" => RowActuators.Layout.rowShift (InstanceData.Reduction.rowLayout s)

abbrev NativeInverses (l : Record s extra) :=
  ∀ (K : Fin n) (ι : ((S).mesh.cells K).resolved),
    let dim := (installedRecord s extra l).toLayout.params.rows K ι
    TensorMap [P] [CMat dim dim]

abbrev installedNativePivots (l : Record s extra) (b : NativePivotBases P S)
    (inverse : NativeInverses l) : ParameterSlices (installedRecord s extra l).toLayout :=
  (installedRecord s extra l).toLayout.nativeParameterSlices b inverse

variable {l : Record s extra}
variable {rows : ResolvedCoefficientRows (Data s extra) (InstanceData.Reduction.rowLayout s).rowShift}
variable {basis : BasisFields (Data s extra) n}
variable {b : NativePivotBases (Data s extra) (InstanceData.Reduction.rowLayout s).rowShift}
variable {inverse : NativeInverses l}

set_option maxRecDepth 2400 in
set_option maxHeartbeats 1100000 in
/-- The relation block uses the native row witness already carried by the
installed program, and the additional basis check can join any enclosing program. -/
theorem installedNativeLinked_of_pass
    (v : (completeCellCertificate (s := s) (extra := extra) l rows basis (installedNativePivots l b inverse)).witness)
    (pass : let B := (installedRecord s extra l).toLayout.pivotBasisCertificate b
      IncludedAt v.val B.premise B.conclusion) :
    ∀ K ι, (((installedNativePivots l b inverse).values K ι).eval (.cons v.val .nil)).get .here =
      (((installedRecord s extra l).toLayout.plan v.val).selection K ι).blockTensor := by
  obtain ⟨row,value⟩ := installedRowWitness_agrees l rows basis (installedNativePivots l b inverse) v
  exact (installedRecord s extra l).toLayout.nativeParameterSlices_linked_of_pass b inverse v.val row value pass

end
end AlpogeBuckmaster.Translation.CellReduction
