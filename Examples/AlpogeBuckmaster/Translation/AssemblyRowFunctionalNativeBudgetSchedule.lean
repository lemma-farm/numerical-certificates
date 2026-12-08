import Translation.AssemblyRowFunctionalNativeBudgetProgram
import Translation.AssemblyRowFunctionalNativeBudgetStatic
import Translation.AssemblyRowFunctionalNativeBandViews

namespace AlpogeBuckmaster.Translation.AssemblyRows

open NumericalCertificates RealNode ComplexNode
open Breakdown.CertCell Assembly AssemblyCellBlocks AssemblyCellBlocks.Packed
open CellReductionCredit (ScalarMap constant)
open CellReductionPivot (Arithmetic binary)
open AssemblyGamma.NativeCertificate
open NativeBand (modelCoefficientTerm)
noncomputable section

local infixl:65 " +ₘ " => binary Arithmetic.add
local infixl:65 " -ₘ " => binary Arithmetic.sub
local infixl:70 " *ₘ " => binary Arithmetic.mul

private abbrev Label := ℤ × ℤ

variable {shift : RowShift.Layout n} (l : CellCalculusRecord.FiniteLayout P shift k)
  {p : CellPlan n} (v : p.Inputs P l.rowCount k)
  (ms : InstanceModel.Layout n) (model : Values P (InstanceModel.Data ms)) (pi : ScalarMap P)
  (degree : Fin n → ℕ)

private def leakLabels (K : Fin n) : Finset Label :=
  (p.modes K).filter fun label =>
    (p.cell l.rowCount K).lookup (fun i => (v.codes K).labelFlags i 0) label ≠ 0

private def activeActuators (K : Fin n) : Finset Label :=
  NativeProgram.actuatorLabels (p.cell l.rowCount K) (v.codes K)

private def slackLabels (K : Fin n) : Finset Label :=
  Finset.univ.map ((l.slackLabel K).trans (Function.Embedding.subtype _))

private def partners (K : Fin n) (g : Fin (v.couplingCodes K).groups) : Finset Label :=
  AssemblyCouplingPacked.selected (p.cell l.rowCount K) ((v.couplingCodes K).rowPartners g)

private def groupHarmonics (K : Fin n) (g : Fin (v.couplingCodes K).groups) : Finset Label :=
  AssemblyCouplingPacked.selected (p.cell l.rowCount K) ((v.couplingCodes K).groupHarmonics g)

private def harmonicLabels (K : Fin n) : Finset Label :=
  AssemblyCouplingPacked.selected (p.cell l.rowCount K) (v.couplingCodes K).harmonicLabels

private def isLow (K : Fin n) (label : Label) : Bool :=
  decide (|label.1| ≤ (l.longCut K : ℤ))

private def weakScalar (s : ScalarMap P) : Region P (Tests 0) :=
  weakTable (TreeGaugePhysical.stackScalars fun _ : Fin 1 => s)

private def strictScalar (s : ScalarMap P) : Region P (Tests 0) :=
  positive (TreeGaugePhysical.stackScalars fun _ : Fin 1 => s)

open Classical in
/-- Algebraic row slacks compiled from the cell and mode code tables, with
all inequality operands read through the common packed projections. -/
def staticWeakRowBudgets (K : Fin n) : List (Region P (Tests 0)) :=
  let s := staticRowBudgetOperands l v ms model pi
  let R := shift.mesh.cells K
  let leak := (leakLabels l v K).toList.flatMap fun ι =>
    let groups := Finset.univ.filter (fun g => ι ∈ partners l v K g)
    let harmonic := decide (∃ ι₀ ∈ R.tested, ι₀ - ι ∈ harmonicLabels l v K)
    [s.mode K ι 0 -ₘ leakDemandView s K (groups.toList.map Fin.val) harmonic true,
      s.mode K ι 1 -ₘ leakDemandView s K (groups.toList.map Fin.val) harmonic false]
  let pair := ((slackLabels l K) ∩ R.resolved).toList.map fun ι => s.leaf K ι 0 -ₘ s.pairSlack K ι
  let budget := R.tested.toList.map fun ι =>
    let groups := Finset.univ.filter fun g => ∃ ι₀ ∈ partners l v K g, ι - ι₀ ∈ groupHarmonics l v K g
    constant 1 -ₘ leakBudgetView s K ι (isLow l K ι) (decide (labelTime ι ≠ 0))
      (decide (ι ∈ activeActuators l v K)) groups.card
  let box := R.resolved.toList.flatMap fun ι =>
    let time := if ι ∈ R.tested then periodDemandView s K ι (labelTime ι) else constant 0
    [s.leaf K ι 1 -ₘ (rowDemandView s K (isLow l K ι) true +ₘ constant 0),
      s.leaf K ι 2 -ₘ (rowDemandView s K (isLow l K ι) false +ₘ time)]
  let band := R.band.toList.flatMap fun ι =>
    [s.mode K ι 11 -ₘ rowDemandView s K (isLow l K ι) true,
      s.mode K ι 12 -ₘ rowDemandView s K (isLow l K ι) false]
  ([s.cell K 3, s.cell K 1 -ₘ s.cell K 2 *ₘ s.cell K 3] ++ leak ++ pair ++ budget ++ box ++ band).map weakScalar

open Classical in
def staticStrictRowBudgets (K : Fin n) : List (Region P (Tests 0)) :=
  let s := staticRowBudgetOperands l v ms model pi
  let R := shift.mesh.cells K
  let groupPartner := (List.finRange (v.couplingCodes K).groups).flatMap fun g =>
    (partners l v K g).toList.map fun ι => constant (if ι ∈ leakLabels l v K then 1 else 0)
  let sources := (R.tested ×ˢ harmonicLabels l v K).image (fun x => x.1 - x.2)
  let deact := (sources.filter fun ι => ι ∉ R.resolved ∧ ι ∉ R.band).toList.map fun ι =>
    constant (if ι ∈ leakLabels l v K then 1 else 0)
  ([s.cell K 2, s.cell K 4, s.cell K 5, s.cell K 6, s.cell K 7] ++
    (slackLabels l K).toList.map (s.pairSlack K) ++
    R.tested.toList.map (fun ι => s.mode K ι 10) ++ groupPartner ++ deact).map strictScalar

open Classical in
/-- If a declared model harmonic lacks a source row or a partner group, its
actual stored coefficient slices must vanish. This includes the declared
zero harmonics without imposing extra coverage on them. -/
def staticRowHarmonicCover (K : Fin n) : List (Region P (Tests 0)) :=
  let R := shift.mesh.cells K
  let fields := [InstanceModel.Field.velocity, .vorticity, .strain, .vorticityGrad]
  let labels := fields.foldr (fun f out => InstanceModel.labels ms K f ∪ out) ∅
  R.tested.toList.flatMap fun ι => labels.toList.flatMap fun α =>
    let source := ι-α
    if source ∈ R.resolved ∨ source ∈ R.band ∨
      ∃ g, source ∈ partners l v K g ∧ α ∈ groupHarmonics l v K g then []
    else fields.flatMap fun f =>
      (List.range f.components).map fun c => vanish (modelCoefficientTerm ms model K f α c (degree K))

def staticRowBudgetRegions : List (Region P (Tests 0)) :=
  (List.ofFn fun K : Fin n =>
    staticWeakRowBudgets l v ms model pi K ++ staticStrictRowBudgets l v ms model pi K ++
      staticRowHarmonicCover l v ms model degree K).flatten

def staticRowBudgetCertificate : Certificate P (Tests 0) :=
  certificate (staticRowBudgetRegions l v ms model pi degree)

end
end AlpogeBuckmaster.Translation.AssemblyRows
