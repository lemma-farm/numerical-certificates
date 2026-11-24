import Certificate.ComplexNode
import Batteries.Tactic.OpenPrivate

namespace AlpogeBuckmaster.Translation.EnergyLeaf
open NumericalCertificates RealNode ComplexNode

private def constant (x : ℤ) : TensorMap Γ [R0] :=
  .bind ((∑ᵀ over [] => Expr.toReal (.integer x)) : Step Γ R0) (.ret (.cons .here .nil))

private def addScalar : TensorMap [R0,R0] [R0] :=
  tensorMap [a,b] =>
    letTensor sum : R0 := ∑ᵀ over [a,b] => a+b;
    yieldTensors [sum]

private def signedProduct (order : ℕ) : TensorMap [R0,R0] [R0] :=
  tensorMap [a,b] =>
    letTensor product : R0 := ∑ᵀ over [a,b] => Expr.toReal (.integer ((-1 : ℤ)^order))*a*b;
    yieldTensors [product]

private def sumMaps (zero : TensorMap Γ [a]) (add : TensorMap [a,a] [a])
    (maps : List (TensorMap Γ [a])) : TensorMap Γ [a] :=
  maps.foldr (fun f rest => (f.pairMaps rest).pipeMaps add) zero

private def determinant : (n : ℕ) → (Fin n → Fin n → TensorMap Γ [R0]) → TensorMap Γ [R0]
  | 0, _ => constant 1
  | n+1, entry => sumMaps (constant 0) addScalar (List.ofFn fun j : Fin (n+1) =>
      ((entry 0 j).pairMaps (determinant n (fun i k => entry i.succ (j.succAbove k))))
        |>.pipeMaps (signedProduct j.val))

private def matrixEntry (i j : Fin n) : TensorMap [Mat n n] [R0] :=
  tensorMap [g] =>
    letTensor a : R0 := ∑ᵀ over [g[k,l] as z] =>
      δ[k,.integer i.val]*z*δ[.integer j.val,l];
    yieldTensors [a]

private def zeroMatrix (n : ℕ) : TensorMap Γ [Mat n n] :=
  .bind ((∑ᵀ (i,j) over [] => 0) : Step Γ (Mat n n)) (.ret (.cons .here .nil))

private def addMatrix (n : ℕ) : TensorMap [Mat n n,Mat n n] [Mat n n] :=
  tensorMap [a,b] =>
    letTensor sum : Mat n n := ∑ᵀ (i,j) over [a[i,j] as x,b[i,j] as y] => x+y;
    yieldTensors [sum]

private def placeEntry (i j : Fin n) : TensorMap [R0] [Mat n n] :=
  tensorMap [a] =>
    letTensor matrix : Mat n n := ∑ᵀ (k,l) over [a] => a*δ[k,.integer i.val]*δ[l,.integer j.val];
    yieldTensors [matrix]

def matrixEntries (n : ℕ) (entry : Fin n → Fin n → TensorMap Γ [R0]) :
    TensorMap Γ [Mat n n] :=
  sumMaps (zeroMatrix n) (addMatrix n) (List.ofFn fun i =>
    sumMaps (zeroMatrix n) (addMatrix n) (List.ofFn fun j =>
      (entry i j).pipeMaps (placeEntry i j)))

private def adjugate : (n : ℕ) → TensorMap [Mat n n] [Mat n n]
  | 0 => zeroMatrix 0
  | n+1 => matrixEntries (n+1) fun i j =>
      let minor := determinant n (fun a b => matrixEntry (j.succAbove a) (i.succAbove b))
      ((constant 1).pairMaps minor).pipeMaps (signedProduct (j.val+i.val))

private def divideAdjugate (n : ℕ) : TensorMap [R0,Mat n n] [CMat n n] :=
  tensorMap [det,adj] =>
    letTensor inverse : CMat n n := ∑ᵀ (i,j) over [det,adj[i,j] as c] => Expr.toComplex (c/det);
    yieldTensors [inverse]

/-- Compute the inverse by the adjugate formula, with division totalized at zero. -/
def gramInverse (n : ℕ) : TensorMap [Mat n n] [CMat n n] :=
  ((determinant n matrixEntry).pairMaps (adjugate n)).pipeMaps (divideAdjugate n)

end AlpogeBuckmaster.Translation.EnergyLeaf
