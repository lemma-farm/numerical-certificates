import Translation.CellCalculusRecordCredit
import Translation.CellReductionJoin
import Auxiliary.CellMesh
import Certificate.ShiftEnclosure

namespace AlpogeBuckmaster.Translation.CellReductionCredit
open NumericalCertificates RealNode ComplexNode Breakdown.CertCell
open CellCalculusRecord (PatchLayout)
open private member_of_fold from Auxiliary.CellMesh
open private segmentIds from Translation.CreditPatchTrace
open private testArgs inverseArgs from Auxiliary.CreditTestForm
open TensorMap (pipeMaps_eval pairMaps_eval)
noncomputable section

abbrev Tests (t g : ℕ) := [R0, Vec t, CVec g]

/-- Every check reads patch geometry, coefficients and matrices from one tensor. -/
structure PlanarProgram (P : TensorTy) (t g : ℕ) where
  patch : PatchLayout P
  testFits : patch.tests ≤ t
  dataFits : patch.dataCount ≤ g
  slope : TensorMap [P] [R0]
  bottom : TensorMap [P] [Mat patch.tests (patch.dr+3)]
  sideTrace : TensorMap [P] [Mat patch.dataCount (patch.dr+4)]

private def read (v : TensorMap [P] [A]) (w : Tensor P) : Tensor A :=
  (v.eval (.cons w .nil)).get .here

private theorem single (x : Tuple Tensor [A]) : x = .cons (x.get .here) .nil := by
  cases x with | cons a tail => cases tail; rfl

private def static (v : TensorMap [P] Δ) : TensorMap (P :: Tests t g) Δ :=
  (TensorMap.ret (.cons .here .nil)).pipeMaps v

private theorem static_eval (v : TensorMap [P] Δ) (w : Tensor P) (q : Tuple Tensor (Tests t g)) :
    (static v).eval (.cons w q) = v.eval (.cons w .nil) := by
  unfold static
  rw [pipeMaps_eval]
  rfl

private def slack : TensorMap (P :: Tests t g) [R0] := .ret (.cons (.next .here) .nil)

private def testVector (n : ℕ) : TensorMap (P :: Tests t g) [Vec n] :=
  tensorMap [_w,_ε,x,_v] =>
    letTensor y : Vec n := ∑ᵀ (i) over [x[i]] => x;
    yieldTensors [y]

private def traceVector (n : ℕ) : TensorMap (P :: Tests t g) [CVec n] :=
  tensorMap [_w,_ε,_x,g] =>
    letTensor y : CVec n := ∑ᵀ (i) over [g[i]] => g;
    yieldTensors [y]

private def endpoint (l : PatchLayout P) (i : ℕ) : TensorMap [P] [R0] :=
  l.knots.pipeMaps (tensorMap [b] =>
    letTensor x : R0 := ShiftEnclosure.readAt b i;
    yieldTensors [x])

private def fromKernel {ss : List Shape} (v : TensorMap (P :: Tests t g) Δ)
    (kernel : TensorMap Δ (ss.map fun s => (⟨.real,s⟩ : TensorTy))) :
    Region P (Tests t g) :=
  ⟨ss,v.pipeMaps kernel⟩

def PlanarProgram.geometryCheck (s : PlanarProgram P t g) : Region P (Tests t g) :=
  fromKernel (ss := [[],[],[],[],[s.patch.segments]])
    (static (s.patch.knots.pairMaps (s.patch.height.pairMaps s.patch.charge)))
    (CreditPatch.geometryResiduals s.patch.segments)

def PlanarProgram.formCheck (s : PlanarProgram P t g) : Region P (Tests t g) :=
  fromKernel (ss := [[s.patch.tests,s.patch.tests],[]])
    ((static s.patch.form).pairMaps ((testVector s.patch.tests).pairMaps slack))
    (CreditPatch.testFormResiduals s.patch.tests)

def PlanarProgram.inverseCheck (s : PlanarProgram P t g) : Region P (Tests t g) :=
  fromKernel (ss := [[]])
    ((static (s.patch.form.pairMaps s.patch.inverse)).pairMaps slack)
    (CreditPatch.inverseResiduals s.patch.tests)

def PlanarProgram.energyCheck (s : PlanarProgram P t g) : Region P (Tests t g) :=
  let p := s.patch
  let geometry := (endpoint p 0).pairMaps ((endpoint p p.segments).pairMaps
    (p.height.pairMaps (p.charge.pairMaps s.slope)))
  fromKernel (ss := [[]])
    ((static p.form).pairMaps ((testVector p.tests).pairMaps ((static geometry).pairMaps slack)))
    (CreditPatch.energyResidual p.tests p.label.2)

def PlanarProgram.dominanceCheck (s : PlanarProgram P t g) : Region P (Tests t g) :=
  let p := s.patch
  fromKernel (ss := [[]])
    ((static (p.inverse.pairMaps (p.trace.pairMaps p.credit))).pairMaps
      ((traceVector p.dataCount).pairMaps slack))
    (CreditPatch.creditMargin p.tests p.dataCount)

private def intSum (n : ℕ) (term : Fin n → Expr V .int) : Expr V .int :=
  (List.finRange n).foldl (fun sum i => sum + term i) 0

private def segmentMap (l : PatchLayout P) : TensorMap [P] [Flags l.dataCount] :=
  tensorMap [_w] =>
    letTensor x : Flags l.dataCount := ∑ᵀ (i) over [] =>
      intSum l.dataCount (fun a => δ[i,.integer a.val]*.integer (l.dataOf a).1.val);
    yieldTensors [x]

def PlanarProgram.traceCheck (s : PlanarProgram P t g) (j : Fin s.patch.segments) :
    Region P (Tests t g) :=
  let p := s.patch
  fromKernel (ss := [[p.tests,p.dr+4]])
    ((static (p.trace.pairMaps ((segmentMap p).pairMaps (s.bottom.pairMaps s.sideTrace)))).pairMaps slack)
    (CreditPatch.traceResiduals p.tests p.dataCount (p.dr+3) j.val)

def PlanarProgram.checks (s : PlanarProgram P t g) : List (Region P (Tests t g)) :=
  s.geometryCheck :: s.formCheck :: s.inverseCheck :: s.energyCheck :: s.dominanceCheck ::
    (List.finRange s.patch.segments).map s.traceCheck

/-- A single real query and complex query cover all patches using finite prefix
projections described by the sizes of their trace and test tables. -/
def certificate (ps : Fin n → PlanarProgram P t g) : Certificate P (Tests t g) where
  premise := ⟨[[]],slack⟩
  conclusion := ((List.finRange n).flatMap fun j => (ps j).checks).foldr Region.inter ⟨[],.ret .nil⟩

/-- Derived-table agreements identify only finite evaluator outputs. No
positivity, coverage, trace or geometric predicate is assumed here. -/
structure PlanarProgram.Links (s : PlanarProgram P t g) (w : Tensor P) : Prop where
  slope : read s.slope w = fun _ => ((s.patch.decode w).testSlope : ℝ)
  bottom : read s.bottom w =
    CreditPatch.physicalBottomCoefficients (s.patch.tables w).geometryPatch (s.patch.tables w).tests
  sideTrace : read s.sideTrace w =
    CreditPatch.segmentTraceTable s.patch.shape (s.patch.dr+4) (s.patch.tables w).side

end
end AlpogeBuckmaster.Translation.CellReductionCredit
