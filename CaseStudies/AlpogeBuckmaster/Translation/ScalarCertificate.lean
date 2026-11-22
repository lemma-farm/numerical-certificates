import Translation.Scalars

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

private def readField (p : Slot Γ ScalarWitness) (f : ScalarField) : Step Γ R0 :=
  ∑ᵀ () over [p[i] as x] => x * kronecker i (.integer (Int.ofNat f.column))

/-- All weak comparisons use the same universally quantified positive slack.
For fixed data, a + ε is positive for every ε > 0 exactly when a ≥ 0. -/
theorem nonnegative_iff_positive_slack (a : ℝ) :
    0 ≤ a ↔ ∀ ε : ℝ, 0 < ε → 0 < a + ε := by
  constructor
  · intro h ε hε
    exact add_pos_of_nonneg_of_pos h hε
  · intro h
    by_contra! hn
    have := h (-a) (neg_pos.mpr hn)
    simp at this

private def factor (w : Expr V .real) : Expr V .real :=
  1 / Expr.sqrt (2 * Expr.pi * (2 * Expr.sqrt w))

private def positiveField (f : ScalarField) : TensorMap [ScalarWitness, R0] [R0] :=
  tensorMap [p, _ε] =>
    letTensor value : R0 := readField p f;
    yieldTensors [value]

private def nonnegativeField (f : ScalarField) : TensorMap [ScalarWitness, R0] [R0] :=
  tensorMap [p, ε] =>
    letTensor value : R0 := readField p f;
    letTensor margin : R0 := ∑ᵀ () over [value[] as v, ε[] as e] => v + e;
    yieldTensors [margin]

private def weightLe : TensorMap [ScalarWitness, R0] [R0] :=
  tensorMap [p, ε] =>
    letTensor weight : R0 := readField p .weight;
    letTensor weightMax : R0 := readField p .weightMax;
    letTensor residual : R0 :=
      ∑ᵀ () over [weight[] as a, weightMax[] as b, ε[] as slack] =>
        (b - a) + slack;
    yieldTensors [residual]

private def transferLt : TensorMap [ScalarWitness, R0] [R0] :=
  tensorMap [p, ε] =>
    letTensor coerciveL2 : R0 := readField p .coerciveL2;
    letTensor rowBound : R0 := readField p .rowBound;
    letTensor gapSize : R0 := readField p .gapSize;
    letTensor residual : R0 :=
      ∑ᵀ () over [coerciveL2[] as a, rowBound[] as b, gapSize[] as c] =>
        1 - (a + b) * c;
    yieldTensors [residual]

private def totalGe : TensorMap [ScalarWitness, R0] [R0] :=
  tensorMap [p, ε] =>
    letTensor coerciveL2 : R0 := readField p .coerciveL2;
    letTensor rowBound : R0 := readField p .rowBound;
    letTensor gapSize : R0 := readField p .gapSize;
    letTensor coerciveTotal : R0 := readField p .coerciveTotal;
    letTensor residual : R0 :=
      ∑ᵀ () over [coerciveL2[] as a, rowBound[] as b, gapSize[] as c, coerciveTotal[] as d, ε[] as slack] =>
        ((1 - (a + b) * c) * d - (a + b)) + slack;
    yieldTensors [residual]

private def formGe : TensorMap [ScalarWitness, R0] [R0] :=
  tensorMap [p, ε] =>
    letTensor modelFormBound : R0 := readField p .modelFormBound;
    letTensor formShift : R0 := readField p .formShift;
    letTensor formBound : R0 := readField p .formBound;
    letTensor residual : R0 :=
      ∑ᵀ () over [modelFormBound[] as a, formShift[] as b, formBound[] as c, ε[] as slack] =>
        (c - (a + b)) + slack;
    yieldTensors [residual]

private def stiffInclusion : TensorMap [ScalarWitness, R0] [R0] :=
  tensorMap [p, ε] =>
    letTensor sizeBound : R0 := readField p .sizeBound;
    letTensor stiffNorm : R0 := readField p .stiffNorm;
    letTensor multiplierWeight : R0 := readField p .multiplierWeight;
    letTensor stiffOffset : R0 := readField p .stiffOffset;
    letTensor stiffRadius : R0 := readField p .stiffRadius;
    letTensor residual : R0 :=
      ∑ᵀ () over [sizeBound[] as a, stiffNorm[] as b, multiplierWeight[] as c, stiffOffset[] as d, stiffRadius[] as e, ε[] as slack] =>
        (e - (2 * a * b / c + d)) + slack;
    yieldTensors [residual]

private def smallFirst : TensorMap [ScalarWitness, R0] [R0] :=
  tensorMap [p, ε] =>
    letTensor coerciveTotal : R0 := readField p .coerciveTotal;
    letTensor weight : R0 := readField p .weight;
    letTensor supBound : R0 := readField p .supBound;
    letTensor residual : R0 :=
      ∑ᵀ () over [coerciveTotal[] as a, weight[] as b, supBound[] as c] =>
        1 - 2 * a * factor b * c;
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
      ∑ᵀ () over [sizeBound[] as a, weight[] as b, periodMax[] as c, twist[] as d, formBound[] as e, actuatorBound[] as f, multiplierWeight[] as g, coerciveTotal[] as h, supBound[] as i, ε[] as slack] =>
        (i ^ 2 - 4 * a ^ 2 * ((1 / b + 2 * (c / d) * e) + 2 * (c / d) * (f / g) + 2 * (c / d) / h)) + slack;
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
      ∑ᵀ () over [sizeBound[] as a, weight[] as b, periodMax[] as c, twist[] as d, formBound[] as e, actuatorBound[] as f, multiplierWeight[] as g, defectMax[] as h, supBound[] as i, ε[] as slack] =>
        (i ^ 2 - (4 * (1 / b + 2 * (c / d) * e) * a ^ 2 + 4 * (c / d) * a * (h + 2 * factor b * a * i + 2 * (f / g) * a))) + slack;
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
      ∑ᵀ () over [coerciveL2[] as a, epsSup[] as b, epsGradSup[] as c, weight[] as d, coercivity[] as e, ratio[] as f, cMu[] as g, ε[] as slack] =>
        (a - Expr.sqrt ((1 + b + c / Expr.sqrt d) ^ 2 / e + f / g) / Expr.sqrt e) + slack;
    yieldTensors [residual]

private def coercivePinGe : TensorMap [ScalarWitness, R0] [R0] :=
  tensorMap [p, ε] =>
    letTensor coercivePin : R0 := readField p .coercivePin;
    letTensor pinWeight : R0 := readField p .pinWeight;
    letTensor coercivity : R0 := readField p .coercivity;
    letTensor residual : R0 :=
      ∑ᵀ () over [coercivePin[] as a, pinWeight[] as b, coercivity[] as c, ε[] as slack] =>
        (a - Expr.sqrt (b / c)) + slack;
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
      ∑ᵀ () over [gapSize[] as a, weight[] as b, centreGrad[] as c, centreSup[] as d, boxGrad[] as e, boxSup[] as f, ε[] as slack] =>
        (a - (factor b * c + d / Expr.sqrt b + (2 / Expr.sqrt 3 / Expr.sqrt b * e + f / Expr.sqrt b))) + slack;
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
      ∑ᵀ () over [formShift[] as a, weight[] as b, centreGrad[] as c, centreSup[] as d, boxGrad[] as e, boxSup[] as f, ε[] as slack] =>
        (a - (factor b * c + d / (2 * Expr.sqrt b) + (2 / Expr.sqrt 3 / (2 * Expr.sqrt b) * e + f / (2 * Expr.sqrt b)))) + slack;
    yieldTensors [residual]

private def coercivityLower : TensorMap [ScalarWitness, R0] [R0] :=
  tensorMap [p, ε] =>
    letTensor coercivity : R0 := readField p .coercivity;
    letTensor residual : R0 :=
      ∑ᵀ () over [coercivity[] as a, ε[] as slack] =>
        (a - (3 / 50)) + slack;
    yieldTensors [residual]

private def coercivityUpper : TensorMap [ScalarWitness, R0] [R0] :=
  tensorMap [p, ε] =>
    letTensor coercivity : R0 := readField p .coercivity;
    letTensor residual : R0 :=
      ∑ᵀ () over [coercivity[] as a, ε[] as slack] =>
        ((3 / 50) - a) + slack;
    yieldTensors [residual]

private def pinWeightLower : TensorMap [ScalarWitness, R0] [R0] :=
  tensorMap [p, ε] =>
    letTensor pinWeight : R0 := readField p .pinWeight;
    letTensor residual : R0 :=
      ∑ᵀ () over [pinWeight[] as a, ε[] as slack] =>
        (a - (1000)) + slack;
    yieldTensors [residual]

private def pinWeightUpper : TensorMap [ScalarWitness, R0] [R0] :=
  tensorMap [p, ε] =>
    letTensor pinWeight : R0 := readField p .pinWeight;
    letTensor residual : R0 :=
      ∑ᵀ () over [pinWeight[] as a, ε[] as slack] =>
        ((1000) - a) + slack;
    yieldTensors [residual]

private def rowWeightMaxLower : TensorMap [ScalarWitness, R0] [R0] :=
  tensorMap [p, ε] =>
    letTensor rowWeightMax : R0 := readField p .rowWeightMax;
    letTensor residual : R0 :=
      ∑ᵀ () over [rowWeightMax[] as a, ε[] as slack] =>
        (a - (400 * (1 + 1 / (2 ^ 18)))) + slack;
    yieldTensors [residual]

private def rowWeightMaxUpper : TensorMap [ScalarWitness, R0] [R0] :=
  tensorMap [p, ε] =>
    letTensor rowWeightMax : R0 := readField p .rowWeightMax;
    letTensor residual : R0 :=
      ∑ᵀ () over [rowWeightMax[] as a, ε[] as slack] =>
        ((400 * (1 + 1 / (2 ^ 18))) - a) + slack;
    yieldTensors [residual]


private abbrev Ren (Γ Δ : List TensorTy) := ∀ {t}, Slot Γ t → Slot Δ t

private def liftRen (r : Ren Γ Δ) : Ren (t :: Γ) (t :: Δ)
  | _, .here => .here
  | _, .next i => .next (r i)

private def renameRefs (r : Ren Γ Δ) : Tuple (Slot Γ) ts → Tuple (Slot Δ) ts
  | .nil => .nil
  | .cons i is => .cons (r i) (renameRefs r is)

private def renameStep (r : Ren Γ Δ) : Step Γ t → Step Δ t
  | .range n => .range n
  | .sum refs body => .sum (renameRefs r refs) body

/-- Inline a residual map and pass its output slots to the rest of the program.
The continuation also receives the embedding of the original input signature. -/
private def inlineMap {Γ Δ : List TensorTy} (r : Ren Γ Δ) (m : TensorMap Γ ts)
    (cont : ∀ {Ξ}, Ren Δ Ξ → Tuple (Slot Ξ) ts → TensorMap Ξ outs) : TensorMap Δ outs :=
  match m with
  | .ret refs => cont (fun i => i) (renameRefs r refs)
  | .bind st tail =>
    .bind (renameStep r st) (inlineMap (liftRen r) tail (fun e vs => cont (fun i => e (.next i)) vs))

/-- Compose two typed tensor programs, substituting all intermediate results
as slots in the same program. -/
def pipeMaps (first : TensorMap Γ Δ) (second : TensorMap Δ Θ) : TensorMap Γ Θ :=
  inlineMap (fun i => i) first fun _ refs =>
    inlineMap (fun i => refs.get i) second fun _ out => .ret out

private def appendSlots (xs : Tuple (Slot Γ) Δ) (ys : Tuple (Slot Γ) Θ) :
    Tuple (Slot Γ) (Δ ++ Θ) :=
  match xs with
  | .nil => ys
  | .cons x tail => .cons x (appendSlots tail ys)

/-- Evaluate both maps on exactly the same input bindings. -/
def pairMaps (f : TensorMap Γ Δ) (g : TensorMap Γ Θ) : TensorMap Γ (Δ ++ Θ) :=
  inlineMap (fun i => i) f fun r xs =>
    inlineMap r g fun s ys => .ret (appendSlots (renameRefs s xs) ys)

private def collect (r : Ren Γ Δ) (ms : List (TensorMap Γ [R0])) :
    TensorMap Δ ((List.replicate ms.length ([] : Shape)).map fun s => ⟨.real, s⟩) :=
  match ms with
  | [] => .ret .nil
  | m :: rest => inlineMap r m fun e v =>
    inlineMap (fun i => i) (collect (fun i => e (r i)) rest) fun e' vs =>
      .ret (.cons (e' (v.get .here)) vs)

private def scalarChecks := [
positiveField .weight, positiveField .multiplierWeight, positiveField .coerciveTotal, positiveField .supBound, positiveField .twist,
  nonnegativeField .stiffRadius, nonnegativeField .coerciveL2, nonnegativeField .coercivePin, nonnegativeField .rowBound, nonnegativeField .gapSize,
  nonnegativeField .formShift, nonnegativeField .actuatorBound, nonnegativeField .modelFormBound, nonnegativeField .sizeBound, nonnegativeField .stiffNorm,
  nonnegativeField .centreSup, nonnegativeField .centreGrad, nonnegativeField .boxSup, nonnegativeField .boxGrad, weightLe,
  transferLt, totalGe, formGe, stiffInclusion, smallFirst,
  smallSecond, smallThird, coerciveL2Ge, coercivePinGe, gapSum,
  shiftSum, coercivityLower, coercivityUpper, pinWeightLower, pinWeightUpper,
  rowWeightMaxLower, rowWeightMaxUpper]

/-- One existential parameter shared by all scalar residuals. -/
def scalarCertificate : Certificate ScalarWitness [R0] where
  premise := ⟨[[]], tensorMap [_p, ε] => yieldTensors [ε]⟩
  conclusion := ⟨List.replicate scalarChecks.length [], collect (fun i => i) scalarChecks⟩

end AlpogeBuckmaster.Translation
