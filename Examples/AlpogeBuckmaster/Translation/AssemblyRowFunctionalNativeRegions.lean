import Translation.AssemblyRowFunctionalNativeCrossView
import Translation.AssemblyRowFunctionalNativeBandDegree
import Translation.AssemblyRowFunctionalNativeBandChecks
import Translation.AssemblyRowFunctionalNativeBandRaw
import Translation.AssemblyRowFunctionalNativeProjectionProgramRegions
import Translation.AssemblyRowFunctionalNativeTestProgram
import Translation.AssemblyRowFunctionalNativeTestView

namespace AlpogeBuckmaster.Translation.InstanceData.Reduction.Native

open NumericalCertificates Breakdown.CertCell Assembly
open AssemblyRows
open AssemblyRows.NativeBand (Coefficients modelCoefficientTerm rowCoefficientTerm
  packedBandSlotFor bandResidual bandRegionsFor)
open TreeCandidate.Program (Values)
noncomputable section
set_option hygiene false
set_option maxRecDepth 2400

variable {n width c e m : ℕ} {P : TensorTy}
variable (s : Reduction.Layout n width c e m) (a : Sources s P) (v : InputLayout s a)
local notation "shift" => (rowLayout s).rowShift
local notation "l" => a.cells.forReduction s a.reduction

private def shapeLabel (K : Fin n) (i : Fin (v.cellPlan.rows K)) : ℤ × ℤ :=
  NativeProgram.actuatorRowLabel (v.assembly.codes K) i

private def shapeSide (K : Fin n) (i : Fin (v.cellPlan.rows K)) : ℕ :=
  (((shift).mesh.cells K).degree (shapeLabel s a v K i)).1.toNat

private def shapeRegion (K : Fin n) (i : Fin (v.cellPlan.rows K)) (j : Fin 3) :
    Region P (AssemblyGamma.NativeCertificate.Tests 0) :=
  let code := v.assembly.codes K
  let label := shapeLabel s a v K i
  let side := shapeSide s a v K i
  let test := rowTestView (shift).rows (rowFamilyInput s a) K label (code.rowTests i) j
  testShapeRegion test (if j = 2 then side-1 else side) (if j = 0 then side-1 else side)

/-- Every selected row and vector component is checked at its statically
declared side degree. The compiler does not inspect a candidate. -/
def InputLayout.rowShapeRegions : List (Region P (AssemblyGamma.NativeCertificate.Tests 0)) :=
  (List.ofFn fun K : Fin n =>
    (List.ofFn fun i : Fin (v.cellPlan.rows K) =>
      List.ofFn fun j : Fin 3 => shapeRegion s a v K i j).flatten).flatten

def InputLayout.rowShapeCertificate :
    Certificate P (AssemblyGamma.NativeCertificate.Tests 0) :=
  AssemblyGamma.NativeCertificate.certificate (v.rowShapeRegions s a)

private def codeLabel (K : Fin n) (i : Fin (v.cellPlan.rows K)) : ℤ × ℤ :=
  ((v.assembly.codes K).rowLabels i 0, (v.assembly.codes K).rowLabels i 1)

private def bandSlotFor
    (rowView : Values P (RowFamily.Data (rowLayout s).rowShift.rows)) (degree : Fin n → ℕ)
    (K : Fin n) (i : Fin (v.cellPlan.rows K)) (ι : ℤ × ℤ) (j : Fin 12) (label : ℤ × ℤ) :
    Coefficients P (max (v.cellPlan.degree K) (degree K + degree K)) :=
  bandResidual j (packedBandSlotFor (v.cellPlan.cell (l).rowCount) v.assembly.blocks K i ι j)
    (fun z => modelCoefficientTerm s.model (rowModelInput s a) K .velocity (label - ι) z.val (degree K))
    (fun z => modelCoefficientTerm s.model (rowModelInput s a) K .vorticity (label - ι) z.val (degree K))
    (fun z => rowCoefficientTerm (rowLayout s).rowShift.rows rowView K label
      ((v.assembly.codes K).rowTests i) z (degree K))

/-- All addresses in these queries come from the mesh and cell codes. The
certificate is compiled before the common parent tensor is quantified. -/
def InputLayout.bandRegions (rowView : Values P (RowFamily.Data (rowLayout s).rowShift.rows))
    (degree : Fin n → ℕ) : List (Region P AssemblyEntryChecksNative.Queries) :=
  let band (K : Fin n) := ((rowLayout s).rowShift.rows.mesh.cells K).band
  bandRegionsFor v.cellPlan.rows band
    (fun K => max (v.cellPlan.degree K) (degree K + degree K)) fun K i ι j =>
      bandSlotFor s a v rowView degree K i ι.val j (codeLabel s a v K i)

/-- Fixed band checks for the common native layout and its original row view. -/
def InputLayout.nativeBandRegions : List (Region P AssemblyEntryChecksNative.Queries) :=
  v.bandRegions s a (rowFamilyInput s a) (staticCrossDegree s)

/-- The projected tail reuses the exact cross-contraction columns compiled
for the band and resolved row map. -/
def InputLayout.nativeRowTailCross :
    v.RowTailCross s a (fun K => staticCrossDegree s K + staticCrossDegree s K) :=
  fun K i ι j => v.crossColumnMap s a (staticCrossDegree s) K i ι.val j

end
end AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
