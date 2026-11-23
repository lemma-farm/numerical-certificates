import Certificate.AdjointDefectEnclosure
import Certificate.AppendBlock

namespace AlpogeBuckmaster.Translation.AdjointDefectScalars
open NumericalCertificates RealNode

inductive Cap where
  | theta | phiGrad | flux | remainder
  | freeValue | freeDual | timeDual
  | pinError | pinRound | pinCoefNorm | total
deriving DecidableEq

def Cap.column : Cap → Fin 11
  | .theta => 0
  | .phiGrad => 1
  | .flux => 2
  | .remainder => 3
  | .freeValue => 4
  | .freeDual => 5
  | .timeDual => 6
  | .pinError => 7
  | .pinRound => 8
  | .pinCoefNorm => 9
  | .total => 10

/-- Each first axis is the adjoint index. The other axes give either named
caps or coordinate data in the original parameter order. -/
structure Layout (P : TensorTy) (k : ℕ) where
  caps : TensorMap [P] [Mat k 11]
  coordinates : TensorMap [P] [Mat k k]
  weights : TensorMap [P] [Mat k k]
  duals : TensorMap [P] [Mat k k]

abbrev width (k : ℕ) := k*11 + k*k + k*k + k*k
abbrev Data (pre k : ℕ) := AppendBlock.Data pre (width k)

private def matrixBlock (k cols offset : ℕ) : TensorMap [Vec (width k)] [Mat k cols] :=
  tensorMap [v] =>
    letTensor m : Mat k cols := ∑ᵀ (i,j) over [v[a] as x] =>
      δ[a, .integer offset + i * .integer cols + j] * x;
    yieldTensors [m]

/-- The scalar suffix is row-major in four consecutive blocks. -/
def packedLayout (pre k : ℕ) : Layout (Data pre k) k where
  caps := (AppendBlock.suffixMap pre (width k)).pipeMaps (matrixBlock k 11 0)
  coordinates := (AppendBlock.suffixMap pre (width k)).pipeMaps (matrixBlock k k (k*11))
  weights := (AppendBlock.suffixMap pre (width k)).pipeMaps (matrixBlock k k (k*11+k*k))
  duals := (AppendBlock.suffixMap pre (width k)).pipeMaps (matrixBlock k k (k*11+k*k+k*k))

def rowMap (i : Fin rows) : TensorMap [Mat rows cols] [Vec cols] :=
  tensorMap [m] =>
    letTensor row : Vec cols := ∑ᵀ (j) over [m[r,c] as x] =>
      x * δ[.integer i.val,r] * δ[j,c];
    yieldTensors [row]

def scalarAt (i : Fin cols) : TensorMap [Vec cols] [R0] :=
  tensorMap [v] =>
    letTensor x : R0 := ShiftEnclosure.readAt v i.val;
    yieldTensors [x]

def capMap (l : Layout P k) (j : Fin k) (c : Cap) : TensorMap [P] [R0] :=
  (l.caps.pipeMaps (rowMap j)).pipeMaps (scalarAt c.column)

def coordinateMap (l : Layout P k) (j : Fin k) : TensorMap [P] [Vec k] :=
  l.coordinates.pipeMaps (rowMap j)

def weightMap (l : Layout P k) (j : Fin k) : TensorMap [P] [Vec k] :=
  l.weights.pipeMaps (rowMap j)

def dualMap (l : Layout P k) (j : Fin k) : TensorMap [P] [Vec k] :=
  l.duals.pipeMaps (rowMap j)

def half : TensorMap [R0] [R0] :=
  tensorMap [x] =>
    letTensor h : R0 := ∑ᵀ over [x] => x / 2;
    yieldTensors [h]

/-- The three weighted remainder tests use half the paper's dual cap. -/
def energyCap (l : Layout P k) (j : Fin k) (c : Cap) : TensorMap [P] [R0] :=
  match c with
  | .remainder | .timeDual => (capMap l j c).pipeMaps half
  | _ => capMap l j c

def freeDualCap (l : Layout P k) (j i : Fin k) : TensorMap [P] [R0] :=
  ((dualMap l j).pipeMaps (scalarAt i)).pipeMaps half

def freeBudgetArgs (l : Layout P k) (j : Fin k) :
    TensorMap [P,R0] [Vec k,Vec k,R0,R0] :=
  let p : TensorMap [P,R0] [P] := .ret (.cons .here .nil)
  let slack : TensorMap [P,R0] [R0] := .ret (.cons (.next .here) .nil)
  ((p.pipeMaps (weightMap l j)).pairMaps (p.pipeMaps (dualMap l j))).pairMaps
    ((p.pipeMaps (capMap l j .freeDual)).pairMaps slack)

/-- This test reads exactly the weights, per-coordinate charges and free
cap used by the decoded unfitted row. -/
def freeBudgetCheck (l : Layout P k) (j : Fin k) : Region P [R0] :=
  ⟨[[k],[],[]], (freeBudgetArgs l j).pipeMaps (AdjointDefectEnclosure.freeBudget k)⟩

end AlpogeBuckmaster.Translation.AdjointDefectScalars
