import Certificate.Scalars

namespace AlpogeBuckmaster.Translation
open NumericalCertificates

/-- The coordinates of the shared scalar witness. The final fields come from the
enclosure, shift and cell data. The decoder must share them with those blocks. -/
inductive ScalarField where
  | weight | weightMax | multiplierWeight | coerciveL2 | coercivePin | rowBound
  | gapSize | formShift | coerciveTotal | actuatorBound | modelFormBound | formBound
  | sizeBound | supBound | twist | periodMax | defectMax | stiffNorm
  | stiffOffset | stiffRadius | epsSup | epsGradSup | ratio | coercivity
  | pinWeight | cMu | centreSup | centreGrad | boxSup | boxGrad
  | rowWeightMax
  deriving DecidableEq, Repr

def ScalarField.column : ScalarField → Nat
  | .weight => 0
  | .weightMax => 1
  | .multiplierWeight => 2
  | .coerciveL2 => 3
  | .coercivePin => 4
  | .rowBound => 5
  | .gapSize => 6
  | .formShift => 7
  | .coerciveTotal => 8
  | .actuatorBound => 9
  | .modelFormBound => 10
  | .formBound => 11
  | .sizeBound => 12
  | .supBound => 13
  | .twist => 14
  | .periodMax => 15
  | .defectMax => 16
  | .stiffNorm => 17
  | .stiffOffset => 18
  | .stiffRadius => 19
  | .epsSup => 20
  | .epsGradSup => 21
  | .ratio => 22
  | .coercivity => 23
  | .pinWeight => 24
  | .cMu => 25
  | .centreSup => 26
  | .centreGrad => 27
  | .boxSup => 28
  | .boxGrad => 29
  | .rowWeightMax => 30


abbrev scalarWidth := ScalarField.rowWeightMax.column + 1
abbrev ScalarWitness : TensorTy := ⟨.real, [scalarWidth]⟩

def readField (p : Slot Γ ScalarWitness) (f : ScalarField) : Step Γ R0 :=
  ∑ᵀ over [p[i] as x] => x * δ[i, .integer (Int.ofNat f.column)]

private def factor (w : Expr V .real) : Expr V .real :=
  1 / Expr.sqrt (2 * Expr.pi * (2 * Expr.sqrt w))

def positiveField (f : ScalarField) : TensorMap [ScalarWitness, R0] [R0] :=
  tensorMap [p, _ε] =>
    letTensor value : R0 := readField p f;
    yieldTensors [value]

def nonnegativeField (f : ScalarField) : TensorMap [ScalarWitness, R0] [R0] :=
  tensorMap [p, ε] =>
    letTensor value : R0 := readField p f;
    letTensor margin : R0 := ∑ᵀ over [value, ε] => value + ε;
    yieldTensors [margin]

private def weightLe : TensorMap [ScalarWitness, R0] [R0] :=
  tensorMap [p, ε] =>
    letTensor weight : R0 := readField p .weight;
    letTensor weightMax : R0 := readField p .weightMax;
    letTensor residual : R0 :=
      ∑ᵀ over [weight, weightMax, ε] =>
        (weightMax - weight) + ε;
    yieldTensors [residual]

private def transferLt : TensorMap [ScalarWitness, R0] [R0] :=
  tensorMap [p, ε] =>
    letTensor coerciveL2 : R0 := readField p .coerciveL2;
    letTensor rowBound : R0 := readField p .rowBound;
    letTensor gapSize : R0 := readField p .gapSize;
    letTensor residual : R0 :=
      ∑ᵀ over [coerciveL2, rowBound, gapSize] =>
        1 - (coerciveL2 + rowBound) * gapSize;
    yieldTensors [residual]

private def totalGe : TensorMap [ScalarWitness, R0] [R0] :=
  tensorMap [p, ε] =>
    letTensor coerciveL2 : R0 := readField p .coerciveL2;
    letTensor rowBound : R0 := readField p .rowBound;
    letTensor gapSize : R0 := readField p .gapSize;
    letTensor coerciveTotal : R0 := readField p .coerciveTotal;
    letTensor residual : R0 :=
      ∑ᵀ over [coerciveL2, rowBound, gapSize, coerciveTotal, ε] =>
        ((1 - (coerciveL2 + rowBound) * gapSize) * coerciveTotal - (coerciveL2 + rowBound)) + ε;
    yieldTensors [residual]

private def formGe : TensorMap [ScalarWitness, R0] [R0] :=
  tensorMap [p, ε] =>
    letTensor modelFormBound : R0 := readField p .modelFormBound;
    letTensor formShift : R0 := readField p .formShift;
    letTensor formBound : R0 := readField p .formBound;
    letTensor residual : R0 :=
      ∑ᵀ over [modelFormBound, formShift, formBound, ε] =>
        (formBound - (modelFormBound + formShift)) + ε;
    yieldTensors [residual]

private def stiffInclusion : TensorMap [ScalarWitness, R0] [R0] :=
  tensorMap [p, ε] =>
    letTensor sizeBound : R0 := readField p .sizeBound;
    letTensor stiffNorm : R0 := readField p .stiffNorm;
    letTensor multiplierWeight : R0 := readField p .multiplierWeight;
    letTensor stiffOffset : R0 := readField p .stiffOffset;
    letTensor stiffRadius : R0 := readField p .stiffRadius;
    letTensor residual : R0 :=
      ∑ᵀ over [sizeBound, stiffNorm, multiplierWeight, stiffOffset, stiffRadius, ε] =>
        (stiffRadius - (2 * sizeBound * stiffNorm / multiplierWeight + stiffOffset)) + ε;
    yieldTensors [residual]

private def smallFirst : TensorMap [ScalarWitness, R0] [R0] :=
  tensorMap [p, ε] =>
    letTensor coerciveTotal : R0 := readField p .coerciveTotal;
    letTensor weight : R0 := readField p .weight;
    letTensor supBound : R0 := readField p .supBound;
    letTensor residual : R0 :=
      ∑ᵀ over [coerciveTotal, weight, supBound] =>
        1 - 2 * coerciveTotal * factor weight * supBound;
    yieldTensors [residual]

private def smallSecond : TensorMap [ScalarWitness, R0] [R0] :=
  tensorMap [p, ε] =>
    letTensor sizeBound : R0 := readField p .sizeBound;
    letTensor weight : R0 := readField p .weight;
    letTensor periodMax : R0 := readField p .periodMax;
    letTensor twist : R0 := readField p .twist;
    letTensor formBound : R0 := readField p .formBound;
    letTensor actuatorBound : R0 := readField p .actuatorBound;
    letTensor multiplierWeight : R0 := readField p .multiplierWeight;
    letTensor coerciveTotal : R0 := readField p .coerciveTotal;
    letTensor supBound : R0 := readField p .supBound;
    letTensor residual : R0 :=
      ∑ᵀ over [sizeBound, weight, periodMax, twist, formBound, actuatorBound, multiplierWeight, coerciveTotal, supBound, ε] =>
        (supBound ^ 2 - 4 * sizeBound ^ 2 * ((1 / weight + 2 * (periodMax / twist) * formBound) + 2 * (periodMax / twist) * (actuatorBound / multiplierWeight) + 2 * (periodMax / twist) / coerciveTotal)) + ε;
    yieldTensors [residual]

private def smallThird : TensorMap [ScalarWitness, R0] [R0] :=
  tensorMap [p, ε] =>
    letTensor sizeBound : R0 := readField p .sizeBound;
    letTensor weight : R0 := readField p .weight;
    letTensor periodMax : R0 := readField p .periodMax;
    letTensor twist : R0 := readField p .twist;
    letTensor formBound : R0 := readField p .formBound;
    letTensor actuatorBound : R0 := readField p .actuatorBound;
    letTensor multiplierWeight : R0 := readField p .multiplierWeight;
    letTensor defectMax : R0 := readField p .defectMax;
    letTensor supBound : R0 := readField p .supBound;
    letTensor residual : R0 :=
      ∑ᵀ over [sizeBound, weight, periodMax, twist, formBound, actuatorBound, multiplierWeight, defectMax, supBound, ε] =>
        (supBound ^ 2 - (4 * (1 / weight + 2 * (periodMax / twist) * formBound) * sizeBound ^ 2 + 4 * (periodMax / twist) * sizeBound * (defectMax + 2 * factor weight * sizeBound * supBound + 2 * (actuatorBound / multiplierWeight) * sizeBound))) + ε;
    yieldTensors [residual]

private def coerciveL2Ge : TensorMap [ScalarWitness, R0] [R0] :=
  tensorMap [p, ε] =>
    letTensor coerciveL2 : R0 := readField p .coerciveL2;
    letTensor epsSup : R0 := readField p .epsSup;
    letTensor epsGradSup : R0 := readField p .epsGradSup;
    letTensor weight : R0 := readField p .weight;
    letTensor coercivity : R0 := readField p .coercivity;
    letTensor ratio : R0 := readField p .ratio;
    letTensor cMu : R0 := readField p .cMu;
    letTensor residual : R0 :=
      ∑ᵀ over [coerciveL2, epsSup, epsGradSup, weight, coercivity, ratio, cMu, ε] =>
        (coerciveL2 - Expr.sqrt ((1 + epsSup + epsGradSup / Expr.sqrt weight) ^ 2 / coercivity + ratio / cMu) / Expr.sqrt coercivity) + ε;
    yieldTensors [residual]

private def coercivePinGe : TensorMap [ScalarWitness, R0] [R0] :=
  tensorMap [p, ε] =>
    letTensor coercivePin : R0 := readField p .coercivePin;
    letTensor pinWeight : R0 := readField p .pinWeight;
    letTensor coercivity : R0 := readField p .coercivity;
    letTensor residual : R0 :=
      ∑ᵀ over [coercivePin, pinWeight, coercivity, ε] =>
        (coercivePin - Expr.sqrt (pinWeight / coercivity)) + ε;
    yieldTensors [residual]

private def gapSum : TensorMap [ScalarWitness, R0] [R0] :=
  tensorMap [p, ε] =>
    letTensor gapSize : R0 := readField p .gapSize;
    letTensor weight : R0 := readField p .weight;
    letTensor centreGrad : R0 := readField p .centreGrad;
    letTensor centreSup : R0 := readField p .centreSup;
    letTensor boxGrad : R0 := readField p .boxGrad;
    letTensor boxSup : R0 := readField p .boxSup;
    letTensor residual : R0 :=
      ∑ᵀ over [gapSize, weight, centreGrad, centreSup, boxGrad, boxSup, ε] =>
        (gapSize - (factor weight * centreGrad + centreSup / Expr.sqrt weight + (2 / Expr.sqrt 3 / Expr.sqrt weight * boxGrad + boxSup / Expr.sqrt weight))) + ε;
    yieldTensors [residual]

private def shiftSum : TensorMap [ScalarWitness, R0] [R0] :=
  tensorMap [p, ε] =>
    letTensor formShift : R0 := readField p .formShift;
    letTensor weight : R0 := readField p .weight;
    letTensor centreGrad : R0 := readField p .centreGrad;
    letTensor centreSup : R0 := readField p .centreSup;
    letTensor boxGrad : R0 := readField p .boxGrad;
    letTensor boxSup : R0 := readField p .boxSup;
    letTensor residual : R0 :=
      ∑ᵀ over [formShift, weight, centreGrad, centreSup, boxGrad, boxSup, ε] =>
        (formShift - (factor weight * centreGrad + centreSup / (2 * Expr.sqrt weight) + (2 / Expr.sqrt 3 / (2 * Expr.sqrt weight) * boxGrad + boxSup / (2 * Expr.sqrt weight)))) + ε;
    yieldTensors [residual]

/-- The three prescribed constants as exact rational numbers. -/
def fixedFields : List (ScalarField × ℕ × ℕ) :=
  [(.coercivity,3,50),(.pinWeight,1000,1),(.rowWeightMax,400*(2^18+1),2^18)]

def fixedField (f : ScalarField) (num den : ℕ) (lower : Bool) : TensorMap [ScalarWitness,R0] [R0] :=
  tensorMap [p,ε] =>
    letTensor value : R0 := readField p f;
    letTensor margin : R0 := ∑ᵀ over [value,ε] =>
      let c := Expr.toReal (.integer num) / Expr.toReal (.integer den)
      (if lower then value-c else c-value) + ε;
    yieldTensors [margin]

/-- Compose two tensor programs, substituting intermediate outputs as slots. -/
abbrev pipeMaps (first : TensorMap Γ Δ) (second : TensorMap Δ Θ) : TensorMap Γ Θ :=
  TensorMap.pipeMaps first second

/-- Run both programs on the same inputs and append their outputs. -/
abbrev pairMaps (f : TensorMap Γ Δ) (g : TensorMap Γ Θ) : TensorMap Γ (Δ ++ Θ) :=
  TensorMap.pairMaps f g

def positiveFields : List ScalarField := [.weight,.multiplierWeight,.coerciveTotal,.supBound,.twist]

def nonnegativeFields : List ScalarField :=
  [.stiffRadius,.coerciveL2,.coercivePin,.rowBound,.gapSize,.formShift,.actuatorBound,
   .modelFormBound,.sizeBound,.stiffNorm,.centreSup,.centreGrad,.boxSup,.boxGrad]

def scalarChecks :=
  positiveFields.map positiveField ++ nonnegativeFields.map nonnegativeField ++ [weightLe,
  transferLt, totalGe, formGe, stiffInclusion, smallFirst,
  smallSecond, smallThird, coerciveL2Ge, coercivePinGe, gapSum,
  shiftSum] ++ fixedFields.flatMap (fun (f,num,den) => [fixedField f num den true, fixedField f num den false])

def collectScalars (ms : List (TensorMap Γ [R0])) :
    TensorMap Γ ((List.replicate ms.length ([] : Shape)).map fun s => ⟨.real,s⟩) :=
  match ms with
  | [] => .ret .nil
  | m :: rest => by
    simpa only [List.length_cons,List.replicate_succ,List.map_cons,List.cons_append,List.nil_append]
      using pairMaps m (collectScalars rest)

/-- One existential parameter shared by all scalar residuals. -/
def scalarChecksCertificate (ms : List (TensorMap [ScalarWitness,R0] [R0])) : Certificate ScalarWitness [R0] where
  premise := ⟨[[]], tensorMap [_p, ε] => yieldTensors [ε]⟩
  conclusion := ⟨List.replicate ms.length [], collectScalars ms⟩

abbrev scalarCertificate := scalarChecksCertificate scalarChecks

end AlpogeBuckmaster.Translation
