import Translation.AssemblyPotentialNativeBudgets
import Translation.CellReductionCreditNativeRecord

namespace AlpogeBuckmaster.Translation.AssemblyPotential.Packed
open NumericalCertificates RealNode Breakdown.CertCell
open CellCalculusRecord CellReductionCredit
noncomputable section

variable {P : TensorTy} {shift : RowShift.Layout n} {k : ℕ}

theorem nativePatchChecks {l : FiniteLayout P shift k} (c : NativeProgram l tests data)
    (w : c.certificate.witness) (j : Fin l.patchCount) :
    CreditPatch.PlanarChecks ((l.patch j).tables w.val) ((l.patch j).creditData w.val) := by
  let planar := c.program.planarWitness (c.creditWitness w)
  have link : (c.program.planar j).Links planar.val :=
    ⟨congrArg (fun xs : Tuple Tensor [R0] => xs.get .here)
      (slopeProjection_eval (l.patch j) w.val),
      bottomProjection_eval (l.patch j) w.val,sideTraceProjection_eval (l.patch j) w.val⟩
  exact planar_of_witness c.program.planar planar j link

/-- Credit geometry is inherited from the existing finite planar program
on the very same native patch coordinates. -/
theorem credit_of_native_witness {l : FiniteLayout P shift k} (c : NativeProgram l tests data)
    (w : c.certificate.witness) (D : CellLayerData k (Fin nC) e m)
    (same : l.toLayout.mesh w.val = D.mesh) :
    ∀ j, Bridge.IsCreditPatch ((l.decodeWithPins w.val D same).creditPatch j) :=
  credit_of_patch_checks l w.val D same (nativePatchChecks c w)

end
end AlpogeBuckmaster.Translation.AssemblyPotential.Packed
