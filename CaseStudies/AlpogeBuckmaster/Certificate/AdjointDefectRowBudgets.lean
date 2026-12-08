import Certificate.AdjointDefectScalars
import Certificate.Adjoint

namespace AlpogeBuckmaster.Translation.AdjointDefectEnclosure

open NumericalCertificates RealNode

/-- The scalar budgets read the installed packed caps and the views of the
shared affine phase, pin coefficients and coordinate domain. -/
structure BudgetLayout (P : TensorTy) (k : ℕ) where
  scalars : AdjointDefectScalars.Layout P k
  weight : TensorMap [P] [R0]
  rate : TensorMap [P] [Vec k]
  pinCoef : Fin k → TensorMap [P] [Vec k]
  coordRadius : TensorMap [P] [Vec k]

private def budgetData (P : TensorTy) : TensorMap [P,R0] [P] := .ret (.cons .here .nil)
private def budgetSlack (P : TensorTy) : TensorMap [P,R0] [R0] := .ret (.cons (.next .here) .nil)

private def fittedFlags (P : TensorTy) (k : ℕ) : TensorMap [P,R0] [Flags k] :=
  .bind (t := Flags k) (∑ᵀ (i) over [] => 0) (.ret (.cons .here .nil))

private def fittedCaps (P : TensorTy) (k : ℕ) : TensorMap [P,R0] [Vec k,Vec k,Vec k,Vec k] :=
  tensorMap [_w,_ε] =>
    letTensor z : Vec k := ∑ᵀ (i) over [] => 0;
    yieldTensors [z,z,z,z]

def rowTotalArgs (b : BudgetLayout P k) (j : Fin k) :
    TensorMap [P,R0] [R0,R0,R0,R0,R0,Flags k,Vec k,Vec k,Vec k,Vec k,Vec k,Vec k,Vec k,
      R0,R0,R0,R0,R0,R0,R0,R0] :=
  let input := budgetData P
  let cap : AdjointDefectScalars.Cap → TensorMap [P,R0] [R0] :=
    fun c => input.pipeMaps (AdjointDefectScalars.capMap b.scalars j c)
  let centre := ((input.pipeMaps b.weight).pairMaps (cap .theta)).pairMaps
    (((cap .phiGrad).pairMaps (cap .flux)).pairMaps (cap .remainder))
  let terms := ((fittedFlags P k).pairMaps (input.pipeMaps (AdjointDefectScalars.coordinateMap b.scalars j))).pairMaps (fittedCaps P k)
  let free := ((input.pipeMaps (AdjointDefectScalars.weightMap b.scalars j)).pairMaps
    (input.pipeMaps b.rate)).pairMaps (((cap .freeValue).pairMaps (cap .freeDual)).pairMaps (cap .timeDual))
  let pin := ((cap .pinError).pairMaps (cap .pinCoefNorm)).pairMaps (cap .pinRound)
  ((centre.pairMaps terms).pairMaps (free.pairMaps pin)).pairMaps ((cap .total).pairMaps (budgetSlack P))

def rowPinArgs (b : BudgetLayout P k) (j : Fin k) :
    TensorMap [P,R0] [Vec k,R0,R0] :=
  ((budgetData P).pipeMaps (b.pinCoef j)).pairMaps
    (((budgetData P).pipeMaps (AdjointDefectScalars.capMap b.scalars j .pinCoefNorm)).pairMaps (budgetSlack P))

def coordinateMargin (k : ℕ) : TensorMap [Vec k,Vec k,R0] [Vec k] :=
  tensorMap [a,b,ε] =>
    letTensor out : Vec k := ∑ᵀ (i) over [a[i] as cap,b[i] as actual,ε] => cap-actual+ε;
    yieldTensors [out]

def rowCoordinateArgs (b : BudgetLayout P k) (j : Fin k) : TensorMap [P,R0] [Vec k,Vec k,R0] :=
  (((budgetData P).pipeMaps (AdjointDefectScalars.coordinateMap b.scalars j)).pairMaps
    ((budgetData P).pipeMaps b.coordRadius)).pairMaps (budgetSlack P)

/-- This one scalar test checks the total, both finite coefficient budgets,
and every coordinate radius on the same packed row. -/
def rowBudgets (b : BudgetLayout P k) (j : Fin k) : Region P [R0] :=
  let free := AdjointDefectScalars.freeBudgetCheck b.scalars j
  let pin : Region P [R0] := ⟨[[],[]], (rowPinArgs b j).pipeMaps (pinBudget k)⟩
  let total : Region P [R0] := ⟨[[]], (rowTotalArgs b j).pipeMaps (Adjoint.total k)⟩
  let coord : Region P [R0] := ⟨[[k]], (rowCoordinateArgs b j).pipeMaps (coordinateMargin k)⟩
  free.inter (pin.inter (total.inter coord))

end AlpogeBuckmaster.Translation.AdjointDefectEnclosure
