import Translation.AssemblyPotentialNativeLocalStatic
import Translation.AssemblyPotentialNativeCornerTest
import Translation.AssemblyPotentialNativeCoverLabels
import Translation.AssemblyRowFunctionalNativeFaces

namespace AlpogeBuckmaster.Translation.AssemblyPotential.Packed

open NumericalCertificates RealNode ComplexNode
open Breakdown.CertCell Assembly CellCalculus CellCalculusRecord
open AssemblyCellBlocks.Packed
open CellReductionCredit (ScalarMap constant scalarCertificate)
open CellReductionPivot (Arithmetic binary entry finiteSum)
open TreeCandidate.Packed (fieldOffset realMatrix)
open private fields from Translation.AssemblyCellBlockPack
open private pairMargin from Translation.AssemblyRowFunctionalNativeBudgetPacked
open private maximum from Translation.AssemblyRowFunctionalNativeFaces
noncomputable section

local infixl:65 " +ₘ " => binary Arithmetic.add
local infixl:70 " *ₘ " => binary Arithmetic.mul
local infixl:70 " /ₘ " => binary Arithmetic.div

private def finiteMax : (n : ℕ) → (Fin (n+1) → ScalarMap P) → ScalarMap P
  | 0, f => f 0
  | n+1, f => maximum (f 0) (finiteMax n (f ∘ Fin.succ))

variable {shift : RowShift.Layout n} (l : FiniteLayout P shift k)
    {p : CellPlan n} (v : p.Inputs P l.rowCount k)
    (model : InstanceModel.Layout n) (modelData : TensorMap [P] [InstanceModel.Data model])
    (credits : Fin l.patchCount → ℤ × ℤ)

local notation "O" => staticLocalOperands l v model modelData
local notation "cm" K => shift.mesh.cells K

private def bandWeight (K : Fin n) (ι : ℤ × ℤ) (j : Fin 12) : ScalarMap P :=
  let width := fun J => (fields (p.cell l.rowCount J)).sum
  let start := (((List.finRange n).take K.val).map width).sum
  let offset := fieldOffset start (fields (p.cell l.rowCount K)) 6
  if h : ι ∈ p.modes K then
    entry (v.blocks.pipeMaps (realMatrix offset)) (p.modeIndex K ⟨ι,h⟩) j
  else constant 0

def bandDemandMap (K : Fin n) (ι : ℤ × ℤ) : Fin 3 → ScalarMap P :=
  let q := (O).header K
  let b := (O).mode K ι
  ![(O).localCurlMap K ι +ₘ q 4 /ₘ q 6 +ₘ b 11,
    finiteMax 8 (fun j => bandWeight l v K ι ⟨j.val, by omega⟩) +ₘ
      gradCostMap *ₘ ((O).localGradMap K ι *ₘ q 1 +ₘ q 5 /ₘ q 8) +ₘ pairMargin l K ι,
    finiteMax 2 (fun j => bandWeight l v K ι ⟨9+j.val, by omega⟩) +ₘ
      gradCostMap *ₘ ((O).localGradMap K ι /ₘ q 0 +ₘ q 5 /ₘ q 7) +ₘ b 12]

private def slackLabels (K : Fin n) : Finset (ℤ × ℤ) :=
  Finset.univ.map ((l.slackLabel K).trans (Function.Embedding.subtype _))

def staticExteriorSupport (K : Fin n) : Finset (ℤ × ℤ) :=
  ((Finset.univ.biUnion (coverGroupPartners l v K)) ∪ coverLeakModes l v K ∪ slackLabels l K ∪
    (((cm K).resolved ×ˢ coverHarmonics l v K).image (fun a => a.1-a.2)) ∪
    Finset.univ.biUnion (fun j => {credits j,-credits j})).filter
      fun ι => ι ∉ (cm K).resolved ∧ ι ∉ (cm K).band

private def creditChargeMap (ι : ℤ × ℤ) : ScalarMap P :=
  finiteSum (List.ofFn fun j : Fin l.patchCount =>
    if labelHarmonic shift.rows.azimuthOrder ι = flipLabel (l.patch j).label ∨
       labelHarmonic shift.rows.azimuthOrder ι = -(flipLabel (l.patch j).label) then
      (l.patch j).charge
    else constant 0)

open Classical in
def exteriorDemandMap (K : Fin n) (ι : ℤ × ℤ) : Fin 3 → ScalarMap P :=
  let q := (O).header K
  let b := (O).mode K ι
  let keep := fun j : Fin (v.couplingCodes K).groups => ι ∈ coverGroupPartners l v K j
  let groups := fun f : (Fin 6 → ScalarMap P) → ScalarMap P =>
    finiteSum (List.ofFn fun j => if keep j then f ((O).group K j.val) else constant 0)
  let leak := fun j => if ι ∈ coverLeakModes l v K then b j else constant 0
  let harmonic := fun demand : ScalarMap P =>
    if ∃ j ∈ (cm K).resolved, j - ι ∈ coverHarmonics l v K then demand else constant 0
  ![groups (fun g => g 0 /ₘ g 2) +ₘ leak 0 +ₘ harmonic ((O).localCurlMap K ι +ₘ q 4 /ₘ q 6),
    groups (fun g => g 4 /ₘ constant 2 *ₘ q 0 *ₘ g 1 /ₘ g 2) +ₘ leak 2 +ₘ
      pairMargin l K ι +ₘ harmonic (gradCostMap *ₘ ((O).localGradMap K ι *ₘ q 1 +ₘ q 5 /ₘ q 8)),
    groups (fun g => g 4 /ₘ constant 2 *ₘ g 1 /ₘ (q 0 *ₘ g 2)) +ₘ leak 1 +ₘ
      harmonic (gradCostMap *ₘ ((O).localGradMap K ι /ₘ q 0 +ₘ q 5 /ₘ q 7)) +ₘ creditChargeMap l ι]

private def corners (K : Fin n) (row : Fin (l.chargeRows+1))
    (demand : Fin 3 → ScalarMap P) : List (Region P [R0]) :=
  (List.finRange 3).flatMap fun j =>
    (List.finRange 4).map fun x => cornerBudgetRegion (l.chargeCorners K) row j x (demand j)

def cornerBudgetRegions (K : Fin n) : List (Region P [R0]) :=
  (cm K).band.toList.flatMap (fun ι =>
    corners l K (EntryChargeData.classRow l.chargeKey ι) (bandDemandMap l v model modelData K ι)) ++
  ((staticExteriorSupport l v credits K).toList.flatMap (fun ι =>
    corners l K (EntryChargeData.classRow l.chargeKey ι) (exteriorDemandMap l v model modelData K ι)) ++
  (corners l K 0 (fun _ => constant 0) ++
  ((List.finRange l.chargeRows).flatMap fun j =>
    let ι := l.chargeKey j
    if ι ∉ (cm K).resolved ∧ ι ∉ (cm K).band ∧ ι ∉ staticExteriorSupport l v credits K
    then corners l K j.succ (fun _ => constant 0) else [])))

def cornerBudgetCertificate : Certificate P [R0] :=
  CellReductionCredit.scalarCertificate ((List.finRange n).flatMap (cornerBudgetRegions l v model modelData credits))

end
end AlpogeBuckmaster.Translation.AssemblyPotential.Packed
