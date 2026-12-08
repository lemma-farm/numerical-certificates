import Translation.AssemblyGammaNativeCertificate
import Translation.AssemblyGammaNativeModeTables
import Translation.AssemblyGammaNativeProjection
import Translation.AssemblyGammaNativeColumnSlices

namespace AlpogeBuckmaster.Translation.AssemblyGamma
open NumericalCertificates RealNode ComplexNode TreeCandidate.Program
open Breakdown.CertCell CellCalculus Assembly CellCalculusRecord
open Breakdown.CellCert.CellAnalysis
open AssemblyCellBlocks AssemblyCellBlocks.Packed
open AssemblyElimination (positiveTable_pos)
open CellReductionCredit (constant scalarAt)
open CellReductionPivot (binary)
noncomputable section
set_option maxRecDepth 2200
set_option maxHeartbeats 1000000
set_option hygiene false
set_option quotPrecheck false

variable {P : TensorTy} {shift : RowShift.Layout n} {k width : ℕ}
variable {p : CellPlan n} (l : FiniteLayout P shift k) (v : p.Inputs P l.rowCount k)
variable (pr : NativeProjections P shift k) (K : Fin n)

private def readColumn {q : ℕ} (A : Values P (ProjectionCoefficients k q)) (g : Weight k) (c : Grad) :
    Values P (CMat (q+1) (q+1)) :=
  NativeTensor.tabulate fun o =>
    NativeTensor.entry A (PlaneJoins.coeffCoord (finProdFinEquiv c) (finSumFinEquiv g) (o 0) (o 1))

def modeCosts {vars : Fin n → ℕ} (v : p.Inputs P vars k) (K : Fin n) (ι : p.modes K) : List (Region P (NativeCertificate.Tests width)) :=
  [NativeCertificate.weakTable (scalarVector (nativeCost v K ι 2)),
   NativeCertificate.weakTable (scalarVector (nativeCost v K ι 6))]

def activeModeTests {vars : Fin n → ℕ} (v : p.Inputs P vars k) (K : Fin n) (ι : p.modes K) : List (Region P (NativeCertificate.Tests width)) :=
  [NativeCertificate.positive (scalarVector (nativeWeight v K ι)),
   NativeCertificate.weakForm (nativeRealGram v K ι)]

def resolvedModeTests (ι : (shift.mesh.cells K).resolved)
    (active : ι.val ∈ p.modes K) (label : ι.val ∈ l.pairLabels) :
    List (Region P (NativeCertificate.Tests width)) :=
  let G := nativeResolved l K ⟨ι.val,label⟩ pr ι
  let N := nativeNormal l K ⟨ι.val,label⟩ pr ι
  [NativeCertificate.weakForm (nativeMargin v K ⟨ι.val,active⟩ G),
   NativeCertificate.weakTable (scalarVector (binary .sub (nativeCost v K ⟨ι.val,active⟩ 6)
     (nativeWeight v K ⟨ι.val,active⟩)))] ++
    (Finset.univ : Finset (Weight k × Grad)).toList.map (fun (g,c) =>
      NativeCertificate.vanish (readColumn N g c))

def otherModeTests (ι : p.modes K) (label : ι.val ∈ l.pairLabels) :
    List (Region P (NativeCertificate.Tests width)) :=
  [NativeCertificate.positive (scalarVector (constant (if nativeLeak v K ι then 1 else 0))),
   NativeCertificate.weakForm (nativeMargin v K ι (gammaOtherMap l K ⟨ι.val,label⟩)),
   NativeCertificate.weakTable (scalarVector (binary .sub (nativeCost v K ι 2) (nativeWeight v K ι)))]

def zeroModeTests (ι : l.pairLabels) : List (Region P (NativeCertificate.Tests width)) :=
  (Finset.univ : Finset (Weight k × Grad)).toList.map (fun (g,c) =>
    NativeCertificate.vanish (profileSlice l K ι.val (finProdFinEquiv c) g))

def nativeModeRegions : List (Region P (NativeCertificate.Tests width)) :=
  ((p.modes K).attach.toList).flatMap (fun ι => modeCosts v K ι ++
    if ι.val ∈ gammaActiveLabels v K then
      activeModeTests v K ι ++
        if label : ι.val ∈ l.pairLabels then
          if h : ι.val ∈ (shift.mesh.cells K).resolved then resolvedModeTests l v pr K ⟨ι.val,h⟩ ι.property label
          else if ι.val ∉ (shift.mesh.cells K).band then otherModeTests l v K ι label else []
        else []
    else []) ++
  (l.pairLabels.attach.toList).flatMap (fun ι =>
    if ι.val ∉ gammaActiveLabels v K ∧ ι.val ∉ (shift.mesh.cells K).band then zeroModeTests l K ι else [])

end
end AlpogeBuckmaster.Translation.AssemblyGamma
