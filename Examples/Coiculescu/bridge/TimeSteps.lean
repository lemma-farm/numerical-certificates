import bridge.StepView
import bridge.TimeLayout
import NumericalCertificates.Auxiliary.Time

/-! One copy of each Taylor template, with its witness indexed by grid time. -/

namespace NonUniqueEuler.Verify.Contract

open NumericalCertificates.Auxiliary

open NumericalCertificates CoefficientContract

noncomputable section

variable {l : EulerLayout}

abbrev TimeRectForms (l : Layout) (q : Fin l.queries) := Face → TimeRatForm l q

def timeStepData (l : EulerLayout) (i : Fin l.storage.steps) : StepData :=
  stepData (StepIndex.ofStorage l i)

def timeSourceForms (q : Fin l.queries) (b : Fin l.storage.steps → Ball) : TimeRectForms l.storage q :=
  fun f => .varyingLiteral (fun t => sourceFace (b t) f)

def timeLambdaForms (q : Fin l.queries) : TimeRectForms l.storage q :=
  fun f => .field (.fixed (Field.lambda q f))

def timeParameterForms (c : Fin l.cells) (q : Fin l.queries) : TimeRectForms l.storage q :=
  ![.field (.fixed (Field.cell c 0)), .field (.fixed (Field.cell c 1)), .literal 0, .literal 0]

def timeJetForms (q : Fin l.queries) (e : Expansion) (j : Jet) (k : Nat) : TimeRectForms l.storage q :=
  fun f => .field (.jet e j (stepCoefficientIndex k) f)

def timeSolutionForms (q : Fin l.queries) (e : Expansion) (k : Nat) : TimeRectForms l.storage q :=
  fun f => .field (.solution e (stepCoefficientIndex k) f)

def timeRowObligation (q : Fin l.queries) (n : Nat) (expr : RowExpr n)
    (xs : Nat → TimeRectForms l.storage q) (out : TimeRectForms l.storage q) : Obligation (Master l.storage) :=
  batchObligation l.storage.steps (rowCertificate n expr)
    (projectTimeComplex (rowForms n xs out false) (rowForms n xs out true))

def timeDenominatorObligation (c : Fin l.cells) (q : Fin l.queries) (ell : Nat) (e : Expansion)
    (k : StepOrder) : Obligation (Master l.storage) :=
  let s := fun t => stepSources (timeStepData l t) e
  timeRowObligation q 4 (denominatorRow ell k)
    (denominatorArgs (timeLambdaForms q) (timeParameterForms c q)
      (timeSourceForms q (fun t => (s t).omega k)) (timeSourceForms q (fun t => (s t).em2 k)))
    (timeJetForms q e .denominator k)

def timeReciprocalObligation (q : Fin l.queries) (e : Expansion) (k : StepOrder) :
    Obligation (Master l.storage) :=
  timeRowObligation q (2 * k.val + 1) (reciprocalRow k)
    (jetArgs (k.val + 1) (timeJetForms q e .denominator) (timeJetForms q e .reciprocal))
    (timeJetForms q e .reciprocal k)

def timePotentialObligation (q : Fin l.queries) (ell : Nat) (e : Expansion) (k : StepOrder) :
    Obligation (Master l.storage) :=
  let s := fun t => stepSources (timeStepData l t) e
  timeRowObligation q (2 * (k.val + 1)) (potentialRow ell k)
    (jetArgs (k.val + 1) (fun j => timeSourceForms q (fun t => (s t).forcing j))
      (timeJetForms q e .reciprocal)) (timeJetForms q e .potential k)

def timeSolutionObligation (q : Fin l.queries) (e : Expansion) (k : StepOrder) :
    Obligation (Master l.storage) :=
  timeRowObligation q (2 * (k.val + 1)) (solutionRow k)
    (jetArgs (k.val + 1) (timeJetForms q e .potential) (timeSolutionForms q e))
    (timeSolutionForms q e (k.val + 2))

def timeFiniteSourceObligation (q : Fin l.queries) : Obligation (Master l.storage) :=
  batchObligation l.storage.steps finiteSourceCertificate <|
    projectTimeReal (s := []) (fun _ : Coord [] =>
      (.varyingLiteral (fun t => finiteSourceFlag (timeStepData l t)) : TimeRatForm l.storage q))

def timePredecessorForms (q : Fin l.queries) (slope : Bool) : TimeRectForms l.storage q :=
  fun f => .field (.predecessor (if slope then slopeFace f else valueFace f))

def timePriorForms (q : Fin l.queries) (slope : Bool) : TimeRectForms l.storage q :=
  fun f => .field (.prior (if slope then slopeFace f else valueFace f))

def timeGronwallForms (q : Fin l.queries) (j : Fin 25) : TimeRatForm l.storage q :=
  gronwallFaceForms (.varyingLiteral (fun t => (timeStepData l t).h.toRatExact))
    (fun k => .field (.gronwall k)) (timeJetForms q .whole .potential 0)
    (timePredecessorForms q false) (timePredecessorForms q true)
    (timePriorForms q false) (timePriorForms q true) j

def timeGronwallObligation (q : Fin l.queries) : Obligation (Master l.storage) :=
  batchObligation l.storage.steps GronwallContract.certificate <|
    projectTimeReal (fun j : Coord [25] => timeGronwallForms q (j 0))

def timeEndpointTermForm (q : Fin l.queries) (slope imag upper : Bool) (j : Fin 17) :
    TimeRatForm l.storage q :=
  let k := if slope then j.val + 1 else j.val
  let e := if j.val = 16 then Expansion.whole else Expansion.point
  .varyingScale (fun t => endpointWeight (timeStepData l t).h.toRatExact slope j)
    (.solution e (stepCoefficientIndex k) (cornerFace imag upper))

def timeEndpointOutputForm (q : Fin l.queries) (slope imag upper : Bool) : TimeRatForm l.storage q :=
  let f := cornerFace imag upper
  .field (.successor (if slope then slopeFace f else valueFace f))

def timeEndpointForms (q : Fin l.queries) (slope imag upper : Bool) (j : Coord [18]) :
    TimeRatForm l.storage q :=
  Fin.lastCases (timeEndpointOutputForm q slope imag upper) (timeEndpointTermForm q slope imag upper) (j 0)

def timeEndpointObligation (q : Fin l.queries) (slope imag : Bool) : Obligation (Master l.storage) :=
  batchObligation l.storage.steps (NumericalCertificates.Auxiliary.ODE.odeCertificate 16) <|
    projectTimeComplex (timeEndpointForms q slope imag false) (timeEndpointForms q slope imag true)

/-- The order fixes the template list. The number of steps appears in the tensor axis. -/
def trajectoryObligations (c : Fin l.cells) (q : Fin l.queries) (ell : Nat) :
    List (Obligation (Master l.storage)) :=
  [timeFiniteSourceObligation q, timeGronwallObligation q] ++
    ([.point, .whole] : List Expansion).flatMap (fun e =>
      (List.finRange 16).flatMap fun k =>
        [timeDenominatorObligation c q ell e k, timeReciprocalObligation q e k,
          timePotentialObligation q ell e k, timeSolutionObligation q e k]) ++
    [timeEndpointObligation q false false, timeEndpointObligation q false true,
      timeEndpointObligation q true false, timeEndpointObligation q true true]

end
end NonUniqueEuler.Verify.Contract
