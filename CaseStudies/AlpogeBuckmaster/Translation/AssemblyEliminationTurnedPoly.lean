import Translation.AssemblyEliminationRadiusProgram
import Translation.AssemblyEliminationTurnProgram

namespace AlpogeBuckmaster.Translation.AssemblyElimination
open NumericalCertificates TreeCandidate.Program CellPolynomials
open Breakdown.CertCell Breakdown.CellCert.CellAnalysis
open Breakdown.CertCell.Assembly
open private gateC gateC_eq from Auxiliary.TreeGaugeKernel
open private pad from Translation.AssemblyEliminationFields
noncomputable section

def addPoly (n : ℕ) : TensorMap [PolyTensor n,PolyTensor n] [PolyTensor n] :=
  tensorMap [a,b] =>
    letTensor out : PolyTensor n := ∑ᵀ (i,j) over [a[i,j] as x,b[i,j] as y] => x+y;
    yieldTensors [out]

theorem addPoly_eval (a b : Tensor (PolyTensor n)) (i j : Fin (n+1)) :
    ((addPoly n).eval (.cons a (.cons b .nil))).get .here (pairCoord i j) =
      a (pairCoord i j) + b (pairCoord i j) := by
  change (∑ u : Coord [n+1,n+1], ∑ v : Coord [n+1,n+1],
    (a u + b v) * gateC i (u 0) * gateC j (u 1) * gateC i (v 0) * gateC j (v 1)) = _
  simp_rw [sumMatrix]
  change (∑ x : Fin (n+1), ∑ y : Fin (n+1), ∑ t : Fin (n+1), ∑ s : Fin (n+1),
    (a (pairCoord x y) + b (pairCoord t s)) * gateC i x * gateC j y * gateC i t * gateC j s) = _
  simp [gateC_eq, mul_ite]

def scalePoly (n : ℕ) : TensorMap [C0,PolyTensor n] [PolyTensor n] :=
  tensorMap [z,a] =>
    letTensor out : PolyTensor n := ∑ᵀ (i,j) over [z,a[i,j] as x] => z*x;
    yieldTensors [out]

theorem scalePoly_eval (z : Tensor C0) (a : Tensor (PolyTensor n)) (i j : Fin (n+1)) :
    ((scalePoly n).eval (.cons z (.cons a .nil))).get .here (pairCoord i j) =
      z (fun r => Fin.elim0 r) * a (pairCoord i j) := by
  let r : Coord [] := fun i => Fin.elim0 i
  let _ : Unique (Coord []) := ⟨⟨r⟩,fun x => funext fun i => Fin.elim0 i⟩
  change (∑ u : Coord [], ∑ v : Coord [n+1,n+1], z u * a v * gateC i (v 0) * gateC j (v 1)) = _
  rw [Fintype.sum_unique, sumMatrix]
  change (∑ x : Fin (n+1), ∑ y : Fin (n+1), z r * a (pairCoord x y) * gateC i x * gateC j y) = _
  simp [gateC_eq, mul_ite, r]

private def addMap (a b : Values P (PolyTensor n)) : Values P (PolyTensor n) :=
  (a.pairMaps b).pipeMaps (addPoly n)

private theorem addMap_at (a b : Values P (PolyTensor n)) (w : Tensor P) (i j : Fin (n+1)) :
    TreeCandidate.Program.read (addMap a b) w (pairCoord i j) =
      TreeCandidate.Program.read a w (pairCoord i j) + TreeCandidate.Program.read b w (pairCoord i j) := by
  rw [addMap, read_pairKernel]
  exact addPoly_eval _ _ i j

private def scalarMap (a : Values P C0) (b : Values P (PolyTensor n)) : Values P (PolyTensor n) :=
  (a.pairMaps b).pipeMaps (scalePoly n)

private theorem scalarMap_at (a : Values P C0) (b : Values P (PolyTensor n)) (w : Tensor P)
    (i j : Fin (n+1)) :
    TreeCandidate.Program.read (scalarMap a b) w (pairCoord i j) =
      TreeCandidate.Program.read a w (fun t => Fin.elim0 t) *
        TreeCandidate.Program.read b w (pairCoord i j) := by
  rw [scalarMap, read_pairKernel]
  exact scalePoly_eval _ _ i j

private def velSlot (c : Fin 3) : Fin 12 := ⟨9+c.val,by omega⟩
private def target (j : Fin 9) : Fin 3 := ⟨j.val/3,by omega⟩

private def velocityCombination (a : Fin 12 → Values P (PolyTensor d)) (m : ℤ) (j : Fin 9) :
    Values P (PolyTensor d) :=
  let term (c : Fin 3) := scalarMap (turnInverseConj m c (target j)) (a (velSlot c))
  addMap (term 0) (addMap (term 1) (term 2))

theorem velocityCombination_at (a : Fin 12 → Values P (PolyTensor d)) (m : ℤ) (j : Fin 9)
    (w : Tensor P) (nonzero : m ≠ 0) (turn : m^2 ≠ 1) (x z : Fin (d+1)) :
    TreeCandidate.Program.read (velocityCombination a m j) w (pairCoord x z) =
      ∑ c : Fin 3, star ((turnMatrix m)⁻¹ c (target j)) *
        TreeCandidate.Program.read (a (velSlot c)) w (pairCoord x z) := by
  rw [Fin.sum_univ_three]
  unfold velocityCombination
  rw [addMap_at, addMap_at]
  simp only [scalarMap_at, turnInverseConj_at m nonzero turn]
  exact add_assoc _ _ _ |>.symm

/-- Use the same gradient slot and turned velocity correction as the paper. -/
def turnedPoly (a : Fin 12 → Values P (PolyTensor d)) (lo hi : Values P R0)
    (m : ℤ) (j : Fin 9) : Values P (PolyTensor (d+1)) :=
  let grad := (a (gradSlot j)).pipeMaps (resizePoly d false)
  if j.val % 3 = 1 then addMap grad (radiusPoly (velocityCombination a m j) lo hi)
  else grad

private abbrev toCoeff (a : Tensor (PolyTensor d)) : Coeff d := fun i j => a (pairCoord i j)

theorem turnedPoly_at (a : Fin 12 → Values P (PolyTensor d)) (lo hi : Values P R0)
    (w : Tensor P) (box : CellBox) (m : ℤ) (j : Fin 9)
    (nonzero : m ≠ 0) (turn : m^2 ≠ 1)
    (left : TreeCandidate.Program.read lo w = fun _ => box.r₁)
    (right : TreeCandidate.Program.read hi w = fun _ => box.r₂) (i z : Fin (d+2)) :
    TreeCandidate.Program.read (turnedPoly a lo hi m j) w (pairCoord i z) =
      turned box m (fun b => toCoeff (TreeCandidate.Program.read (a b) w)) j i z := by
  unfold turnedPoly turned
  by_cases h : j.val % 3 = 1
  · rw [ite_eq_left h, ite_eq_left h, addMap_at, read_pipeMaps, resizePoly_at false,
      radiusPoly_at _ _ _ _ _ left right]
    have velocity : toCoeff (TreeCandidate.Program.read (velocityCombination a m j) w) =
      ∑ c : Fin 3, (starRingEnd ℂ) ((turnMatrix m)⁻¹ c (target j)) •
        toCoeff (TreeCandidate.Program.read (a (velSlot c)) w) := by
      funext x y
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact velocityCombination_at a m j w nonzero turn x y
    exact congrArg (fun c : Coeff d =>
      pad (toCoeff (TreeCandidate.Program.read (a (gradSlot j)) w)) i z + mulRadius box c i z) velocity
  · rw [ite_eq_right h, ite_eq_right h, read_pipeMaps, resizePoly_at false]
    simp

end
end AlpogeBuckmaster.Translation.AssemblyElimination
