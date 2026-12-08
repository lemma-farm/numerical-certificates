import Translation.CellReductionPivotArithmetic

namespace AlpogeBuckmaster.Translation.AssemblyPotential
open NumericalCertificates RealNode
open CellReductionCredit (ScalarMap constant positive weak scalarCertificate)
open CellReductionPivot (Arithmetic binary power)
noncomputable section

/-- Fixed scalar views and mode dictionaries of one native assembly layout. -/
structure LocalOperands (P : TensorTy) (n : ℕ) where
  header : Fin n → Fin 12 → ScalarMap P
  errors : Fin n → Fin 4 → ScalarMap P
  mode : Fin n → (ℤ × ℤ) → Fin 13 → ScalarMap P
  leaf : Fin n → (ℤ × ℤ) → Fin 6 → ScalarMap P
  balance : Fin n → (ℤ × ℤ) → Fin 2 → ScalarMap P
  group : Fin n → ℕ → Fin 6 → ScalarMap P
  radius : Fin n → ScalarMap P
  longCut : Fin n → ℕ
  potentialCut : Fin n → ℕ
  groups : Fin n → ℕ
  resolved : Fin n → Finset (ℤ × ℤ)
  band : Fin n → Finset (ℤ × ℤ)

local infixl:65 " +ₘ " => binary Arithmetic.add
local infixl:65 " -ₘ " => binary Arithmetic.sub
local infixl:70 " *ₘ " => binary Arithmetic.mul
local infixl:70 " /ₘ " => binary Arithmetic.div

/-- This square root is evaluated by the certificate over the reals. -/
def sqrtRatMap (a b : ℤ) : ScalarMap P := tensorMap [_w] =>
  letTensor x : R0 := ∑ᵀ over [] => Expr.sqrt (Expr.toReal (.integer a) / Expr.toReal (.integer b));
  yieldTensors [x]

def gradCostMap : ScalarMap P := constant 3 /ₘ (constant 2 *ₘ sqrtRatMap 2 1)

def LocalOperands.longFactorMap (s : LocalOperands P n) (K : Fin n) (ι : ℤ × ℤ) : ScalarMap P :=
  if |ι.1| ≤ (s.potentialCut K : ℤ) then s.header K 11
  else constant 1 +ₘ (constant 1 /ₘ s.header K 11)

def LocalOperands.localCurlMap (s : LocalOperands P n) (K : Fin n) (ι : ℤ × ℤ) : ScalarMap P :=
  s.header K 2 +ₘ s.longFactorMap K ι *ₘ s.header K 9

def LocalOperands.localGradMap (s : LocalOperands P n) (K : Fin n) (ι : ℤ × ℤ) : ScalarMap P :=
  s.header K 3 +ₘ s.longFactorMap K ι *ₘ s.header K 10

def LocalOperands.strictHeader (s : LocalOperands P n) (K : Fin n) : Fin 6 → ScalarMap P :=
  fun j => s.header K (![0,1,6,7,8,11] j)

def LocalOperands.weakHeader (s : LocalOperands P n) (K : Fin n) : Fin 11 → ScalarMap P :=
  let q := s.header K
  ![q 2, q 3, q 9, q 10, q 4 -ₘ s.errors K 0, q 5 -ₘ s.errors K 1,
    q 9, q 10, constant (s.longCut K : ℤ) -ₘ constant (s.potentialCut K : ℤ),
    q 2 -ₘ s.errors K 2, q 3 -ₘ s.errors K 3]

def LocalOperands.weakGroup (s : LocalOperands P n) (K : Fin n) (g : ℕ) : Fin 3 → ScalarMap P :=
  let q := s.group K g
  ![q 0, q 1, constant 0 -ₘ power ((q 4 -ₘ sqrtRatMap 7 2) *ₘ (q 4 -ₘ sqrtRatMap 9 2)) 2]

def LocalOperands.resolvedCost (s : LocalOperands P n) (K : Fin n) (ι : ℤ × ℤ) : Fin 6 → ScalarMap P :=
  let q := s.header K
  let l := s.leaf K ι
  let b := s.balance K ι
  let cost := s.mode K ι
  let r := s.radius K
  let g := gradCostMap (P := P)
  ![cost 3 -ₘ (l 0 +ₘ b 0 +ₘ r *ₘ (constant 2 *ₘ q 4 /ₘ q 6 +ₘ g *ₘ q 5 /ₘ q 8)),
    cost 4 -ₘ (l 1 +ₘ b 1 +ₘ r *ₘ (g *ₘ q 5 /ₘ q 7)),
    cost 5 -ₘ l 2,
    l 3 -ₘ s.localCurlMap K ι,
    l 4 -ₘ g *ₘ (s.localGradMap K ι *ₘ q 1),
    l 5 -ₘ g *ₘ (s.localGradMap K ι /ₘ q 0)]

def LocalOperands.allowance (s : LocalOperands P n) (K : Fin n) (ι : ℤ × ℤ) : Fin 2 → ScalarMap P :=
  fun j => s.mode K ι (![11,12] j)

private def strictTests (f : Fin m → ScalarMap P) : List (Region P [R0]) :=
  (List.finRange m).map fun i => positive (f i)

private def weakTests (f : Fin m → ScalarMap P) : List (Region P [R0]) :=
  (List.finRange m).map fun i => weak (constant 0) (f i)

def LocalOperands.cellRegions (s : LocalOperands P n) (K : Fin n) : List (Region P [R0]) :=
  strictTests (s.strictHeader K) ++ weakTests (s.weakHeader K) ++
    ((s.resolved K).toList.flatMap fun ι =>
      strictTests (s.balance K ι) ++ weakTests (s.resolvedCost K ι)) ++
    ((List.finRange (s.groups K)).flatMap fun g =>
      positive (s.group K g.val 2) :: weakTests (s.weakGroup K g.val)) ++
    ((s.band K).toList.flatMap fun ι => weakTests (s.allowance K ι))

def LocalOperands.regions (s : LocalOperands P n) : List (Region P [R0]) :=
  (List.finRange n).flatMap s.cellRegions

/-- A finite scalar certificate reads the original parent tensor. -/
def LocalOperands.certificate (s : LocalOperands P n) : Certificate P [R0] :=
  scalarCertificate s.regions

end
end AlpogeBuckmaster.Translation.AssemblyPotential
