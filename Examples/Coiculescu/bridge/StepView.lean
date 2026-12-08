import bridge.Mesh
import NumericalCertificates.Auxiliary.Shared
import bridge.Gronwall
import NumericalCertificates.Auxiliary.ODE

/-! Project one Euler link's Taylor and Grönwall contracts from the common witness. -/

namespace NonUniqueEuler.Verify.Contract

open NumericalCertificates.Auxiliary

open NumericalCertificates CoefficientContract

noncomputable section

variable {l : EulerLayout}

abbrev StepIndex := Fin profileGrid.steps.length
abbrev StepOrder := Fin 16
abbrev RectForms (l : Layout) := Face → RatForm l

def StepIndex.storage (i : StepIndex) (l : EulerLayout) : Fin l.storage.steps :=
  i.cast l.storage_grid_steps.symm

def StepIndex.ofStorage (l : EulerLayout) (i : Fin l.storage.steps) : StepIndex :=
  i.cast l.storage_grid_steps

/-- The selected step's analytic input data, shared by every contour query. -/
def stepData (i : StepIndex) : StepData := profileGrid.steps.get i

structure StepSources where
  omega : Nat → Ball
  em2 : Nat → Ball
  forcing : Nat → Ball

def stepSources (sd : StepData) : Expansion → StepSources
  | .point => ⟨(sd.Omg.getD · Ball.zero), (sd.pt.em2.getD · Ball.zero), (sd.pt.fs.getD · Ball.zero)⟩
  | .whole => ⟨(sd.OmgI.getD · Ball.zero), (sd.iv.em2.getD · Ball.zero), (sd.iv.fs.getD · Ball.zero)⟩

def StepSources.finiteAt (s : StepSources) (k : Nat) : Bool :=
  (s.omega k).isFinite && (s.em2 k).isFinite && (s.forcing k).isFinite

def sourceDataFinite (sd : StepData) : Bool :=
  (List.finRange 16).all fun k =>
    (stepSources sd .point).finiteAt k && (stepSources sd .whole).finiteAt k

def sourceFace (b : Ball) : Face → Rat :=
  let m := b.mid.toRatExact
  let r := (b.rad.toDy?.getD Dy.zero).toRatExact
  ![m - r, m + r, 0, 0]

/-- The interval of a source ball is used only when the separate finiteness clause holds. -/
def sourceForms (b : Ball) : RectForms l.storage := fun f => .literal (sourceFace b f)

def lambdaForms (q : Fin l.queries) : RectForms l.storage := fun f => .field (Field.lambda q f)

def parameterForms (c : Fin l.cells) : RectForms l.storage :=
  ![.field (Field.cell c 0), .field (Field.cell c 1), .literal 0, .literal 0]

def predecessorForms (q : Fin l.queries) (i : StepIndex) (slope : Bool) : RectForms l.storage :=
  fun f => .field (Field.predecessor q (i.storage l) (if slope then slopeFace f else valueFace f))

def successorForms (q : Fin l.queries) (i : StepIndex) (slope : Bool) : RectForms l.storage :=
  fun f => .field (Field.successor q (i.storage l) (if slope then slopeFace f else valueFace f))

def priorForms (q : Fin l.queries) (i : StepIndex) (slope : Bool) : RectForms l.storage :=
  fun f => .field (Field.prior q (i.storage l) (if slope then slopeFace f else valueFace f))

def stepCoefficientIndex (k : Nat) : Fin 18 := ⟨k % 18, Nat.mod_lt _ (by decide)⟩

def jetForms (q : Fin l.queries) (i : StepIndex) (e : Expansion) (j : Jet) (k : Nat) :
    RectForms l.storage := fun f =>
  .field (Field.jet q (i.storage l) e j (stepCoefficientIndex k) f)

def solutionForms (q : Fin l.queries) (i : StepIndex) (e : Expansion) (k : Nat) :
    RectForms l.storage := fun f => .field (Field.solution q (i.storage l) e (stepCoefficientIndex k) f)

/-- A complex lower or upper corner uses one real face and one imaginary face. -/
def cornerFace (imag upper : Bool) : Face :=
  if imag then if upper then 3 else 2 else if upper then 1 else 0

/-- The coordinate convention of `CoefficientContract.packBoxes`. -/
def rowForms {α : Type} (n : Nat) (xs : Nat → Face → α) (out : Face → α)
    (imag : Bool) (j : Coord [2 * (n + 1)]) : α :=
  let k := (j 0).val / 2
  (if k < n then xs k else out) (cornerFace imag (if (j 0).val % 2 = 0 then false else true))

def rowObligation (n : Nat) (expr : RowExpr n) (xs : Nat → RectForms l.storage)
    (out : RectForms l.storage) : Obligation (Master l.storage) :=
  ⟨WitnessTy n, Probes n, rowCertificate n expr,
    projectComplex (rowForms n xs out false) (rowForms n xs out true)⟩

def denominatorObligation (c : Fin l.cells) (q : Fin l.queries) (i : StepIndex)
    (ell : Nat) (e : Expansion) (k : StepOrder) : Obligation (Master l.storage) :=
  let s := stepSources (stepData i) e
  rowObligation 4 (denominatorRow ell k)
    (denominatorArgs (lambdaForms q) (parameterForms c) (sourceForms (s.omega k))
      (sourceForms (s.em2 k))) (jetForms q i e .denominator k)

def reciprocalObligation (q : Fin l.queries) (i : StepIndex) (e : Expansion) (k : StepOrder) :
    Obligation (Master l.storage) :=
  rowObligation (2 * k.val + 1) (reciprocalRow k)
    (jetArgs (k.val + 1) (jetForms q i e .denominator) (jetForms q i e .reciprocal))
    (jetForms q i e .reciprocal k)

def potentialObligation (q : Fin l.queries) (i : StepIndex) (ell : Nat) (e : Expansion)
    (k : StepOrder) : Obligation (Master l.storage) :=
  let s := stepSources (stepData i) e
  rowObligation (2 * (k.val + 1)) (potentialRow ell k)
    (jetArgs (k.val + 1) (fun j => sourceForms (s.forcing j)) (jetForms q i e .reciprocal))
    (jetForms q i e .potential k)

def solutionObligation (q : Fin l.queries) (i : StepIndex) (e : Expansion) (k : StepOrder) :
    Obligation (Master l.storage) :=
  rowObligation (2 * (k.val + 1)) (solutionRow k)
    (jetArgs (k.val + 1) (jetForms q i e .potential) (solutionForms q i e))
    (solutionForms q i e (k.val + 2))

abbrev SourceFlagTy : TensorTy := ⟨.real, []⟩

def finiteSourceFlag (sd : StepData) : Rat := if sourceDataFinite sd then 1 else 0

/-- The residual is a fixed grid-data check, independent of any proposed trajectory. -/
def finiteSourceCertificate : Certificate SourceFlagTy [] :=
  ⟨⟨[], .ret .nil⟩, ⟨[[]], .ret (.cons .here .nil)⟩⟩

def finiteSourceObligation (l : EulerLayout) (i : StepIndex) : Obligation (Master l.storage) :=
  ⟨SourceFlagTy, [], finiteSourceCertificate, projectReal (fun _ => .literal (finiteSourceFlag (stepData i)))⟩

def gronwallFaceForms {α : Type} (h : α) (params : Fin 4 → α) (q a b u v : Face → α) : Fin 25 → α :=
  ![h, params 0, params 1, params 2, params 3, q 0, q 1, q 2, q 3, a 0, a 1, a 2, a 3,
    b 0, b 1, b 2, b 3, u 0, u 1, u 2, u 3, v 0, v 1, v 2, v 3]

def gronwallForms (q : Fin l.queries) (i : StepIndex) (j : Fin 25) : RatForm l.storage :=
  gronwallFaceForms (.literal (stepData i).h.toRatExact) (fun k => .field (Field.gronwall q (i.storage l) k))
    (jetForms q i .whole .potential 0) (predecessorForms q i false) (predecessorForms q i true)
    (priorForms q i false) (priorForms q i true) j

def gronwallObligation (q : Fin l.queries) (i : StepIndex) : Obligation (Master l.storage) :=
  ⟨GronwallContract.WitnessTy, GronwallContract.Tests, GronwallContract.certificate,
    projectReal (fun j => gronwallForms q i (j 0))⟩

/-- A projection of the Taylor sum uses exact rational multiples of jet faces. -/
def endpointWeight (h : Rat) (slope : Bool) (j : Fin 17) : Rat :=
  if slope then (j.val + 1 : Rat) * h ^ j.val else h ^ j.val

def endpointTermForm (q : Fin l.queries) (i : StepIndex) (slope imag upper : Bool)
    (j : Fin 17) : RatForm l.storage :=
  let h := (stepData i).h.toRatExact
  let k := if slope then j.val + 1 else j.val
  let e := if j.val = 16 then Expansion.whole else Expansion.point
  .scaled (endpointWeight h slope j)
    (Field.solution q (i.storage l) e (stepCoefficientIndex k) (cornerFace imag upper))

def endpointForms (q : Fin l.queries) (i : StepIndex) (slope imag upper : Bool)
    (j : Coord [18]) : RatForm l.storage :=
  Fin.lastCases (successorForms q i slope (cornerFace imag upper))
    (endpointTermForm q i slope imag upper) (j 0)

def endpointObligation (q : Fin l.queries) (i : StepIndex) (slope imag : Bool) :
    Obligation (Master l.storage) :=
  ⟨NumericalCertificates.Auxiliary.ODE.ODEWitnessTy 16, NumericalCertificates.Auxiliary.ODE.ODETests 16, NumericalCertificates.Auxiliary.ODE.odeCertificate 16,
    projectComplex (endpointForms q i slope imag false) (endpointForms q i slope imag true)⟩

/-- All projections share one predecessor, prior, successor, and the same two coefficient jets. -/
def stepObligations (c : Fin l.cells) (q : Fin l.queries) (i : StepIndex) (ell : Nat) :
    List (Obligation (Master l.storage)) :=
  [finiteSourceObligation l i, gronwallObligation q i] ++
    ([.point, .whole] : List Expansion).flatMap (fun e =>
      (List.finRange 16).flatMap fun k =>
        [denominatorObligation c q i ell e k, reciprocalObligation q i e k,
          potentialObligation q i ell e k, solutionObligation q i e k]) ++
    [endpointObligation q i false false, endpointObligation q i false true,
      endpointObligation q i true false, endpointObligation q i true true]

end
end NonUniqueEuler.Verify.Contract
