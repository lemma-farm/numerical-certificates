import Translation.AssemblyEliminationMatrixProgram

namespace AlpogeBuckmaster.Translation.AssemblyElimination
open NumericalCertificates ComplexNode TreeCandidate.Program Matrix
open TreeGauge (productValue productValue_at)
open private gateC gateC_eq from Auxiliary.TreeGaugeKernel
noncomputable section

abbrev matrixOfTensor (a : Tensor (CMat r c)) : Matrix (Fin r) (Fin c) ℂ :=
  fun i j => a (pairCoord i j)

def negateMatrix (r c : ℕ) : Values (CMat r c) (CMat r c) :=
  tensorMap [a] =>
    letTensor m : CMat r c := ∑ᵀ (i,j) over [a[i,j] as z] => -z;
    yieldTensors [m]

theorem negateMatrix_at (a : Tensor (CMat r c)) (i : Fin r) (j : Fin c) :
    TreeCandidate.Program.read (negateMatrix r c) a (pairCoord i j) = -a (pairCoord i j) := by
  change (∑ u : Coord [r,c], -a u * gateC i (u 0) * gateC j (u 1)) = _
  rw [sumMatrix]
  change (∑ x : Fin r, ∑ y : Fin c, -a (pairCoord x y) * gateC i x * gateC j y) = _
  simp [gateC_eq, mul_ite]

def adjointRect (r c : ℕ) : Values (CMat r c) (CMat c r) :=
  tensorMap [a] =>
    letTensor adj : CMat c r := ∑ᵀ (i,j) over [a[j,i] as z] => Expr.pair z.re (-z.im);
    yieldTensors [adj]

theorem adjointRect_at (a : Tensor (CMat r c)) (i : Fin c) (j : Fin r) :
    TreeCandidate.Program.read (adjointRect r c) a (pairCoord i j) = star (a (pairCoord j i)) := by
  change (∑ u : Coord [r,c], star (a u) * gateC j (u 0) * gateC i (u 1)) = _
  rw [sumMatrix]
  change (∑ x : Fin r, ∑ y : Fin c, star (a (pairCoord x y)) * gateC j x * gateC i y) = _
  simp [gateC_eq, mul_ite]

def matrixProduct (a : Values P (CMat r n)) (b : Values P (CMat n c)) : Values P (CMat r c) :=
  (a.pairMaps b).pipeMaps (TreeGauge.complexProduct r n c)

theorem matrixProduct_at (a : Values P (CMat r n)) (b : Values P (CMat n c)) (w : Tensor P) :
    matrixOfTensor (TreeCandidate.Program.read (matrixProduct a b) w) =
      matrixOfTensor (TreeCandidate.Program.read a w) * matrixOfTensor (TreeCandidate.Program.read b w) := by
  ext i j
  change TreeCandidate.Program.read (matrixProduct a b) w (pairCoord i j) = _
  rw [matrixProduct, read_pairKernel]
  exact productValue_at _ _ i j

def addMatrixMaps (a b : Values P (CMat r c)) : Values P (CMat r c) :=
  (a.pairMaps b).pipeMaps (addMatrix r c)

def subtractMatrixMaps (a b : Values P (CMat r c)) : Values P (CMat r c) :=
  addMatrixMaps a (b.pipeMaps (negateMatrix r c))

theorem addMatrixMaps_at (a b : Values P (CMat r c)) (w : Tensor P) :
    matrixOfTensor (TreeCandidate.Program.read (addMatrixMaps a b) w) =
      matrixOfTensor (TreeCandidate.Program.read a w) + matrixOfTensor (TreeCandidate.Program.read b w) := by
  ext i j
  change TreeCandidate.Program.read (addMatrixMaps a b) w (pairCoord i j) = _
  rw [addMatrixMaps, read_pairKernel]
  exact addMatrix_eval _ _ i j

theorem subtractMatrixMaps_at (a b : Values P (CMat r c)) (w : Tensor P) :
    matrixOfTensor (TreeCandidate.Program.read (subtractMatrixMaps a b) w) =
      matrixOfTensor (TreeCandidate.Program.read a w) - matrixOfTensor (TreeCandidate.Program.read b w) := by
  rw [subtractMatrixMaps, addMatrixMaps_at, read_pipeMaps]
  ext i j
  change TreeCandidate.Program.read a w (pairCoord i j) +
    TreeCandidate.Program.read (negateMatrix r c) (TreeCandidate.Program.read b w) (pairCoord i j) = _
  rw [negateMatrix_at]
  rfl

/-- Congruence by the native rectangular range or eliminated row map. -/
def sandwich (f : Values P (CMat r c)) (a : Values P (CMat r r)) :
    Values P (CMat c c) :=
  matrixProduct (matrixProduct (f.pipeMaps (adjointRect r c)) a) f

theorem sandwich_at (f : Values P (CMat r c)) (a : Values P (CMat r r)) (w : Tensor P) :
    matrixOfTensor (TreeCandidate.Program.read (sandwich f a) w) =
      (matrixOfTensor (TreeCandidate.Program.read f w))ᴴ *
        matrixOfTensor (TreeCandidate.Program.read a w) * matrixOfTensor (TreeCandidate.Program.read f w) := by
  rw [sandwich, matrixProduct_at, matrixProduct_at, read_pipeMaps]
  have adj : matrixOfTensor (TreeCandidate.Program.read (adjointRect r c) (TreeCandidate.Program.read f w)) =
      (matrixOfTensor (TreeCandidate.Program.read f w))ᴴ := by
    ext i j
    exact adjointRect_at _ i j
  rw [adj]

variable {rows vars : ℕ}

def schurView (rowMap bandRow : Values P (CMat rows vars)) (inverse : Values P (CMat rows rows)) :
    Values P (CMat vars vars) :=
  sandwich (subtractMatrixMaps rowMap bandRow) inverse

theorem schurView_at (rowMap bandRow : Values P (CMat rows vars)) (inverse : Values P (CMat rows rows))
    (w : Tensor P) :
    let f := matrixOfTensor (TreeCandidate.Program.read rowMap w) -
      matrixOfTensor (TreeCandidate.Program.read bandRow w)
    matrixOfTensor (TreeCandidate.Program.read (schurView rowMap bandRow inverse) w) =
      fᴴ * matrixOfTensor (TreeCandidate.Program.read inverse w) * f := by
  simp only [schurView, sandwich_at, subtractMatrixMaps_at]

def residualView (potential pairing top band schur cell energy : Values P (CMat d d)) :
    Values P (CMat d d) :=
  subtractMatrixMaps (addMatrixMaps (addMatrixMaps
    (subtractMatrixMaps (addMatrixMaps potential pairing) top) band) schur)
    (subtractMatrixMaps cell energy)

theorem residualView_at (potential pairing top band schur cell energy : Values P (CMat d d)) (w : Tensor P) :
    matrixOfTensor (TreeCandidate.Program.read (residualView potential pairing top band schur cell energy) w) =
      matrixOfTensor (TreeCandidate.Program.read potential w) + matrixOfTensor (TreeCandidate.Program.read pairing w) -
      matrixOfTensor (TreeCandidate.Program.read top w) + matrixOfTensor (TreeCandidate.Program.read band w) +
      matrixOfTensor (TreeCandidate.Program.read schur w) -
      (matrixOfTensor (TreeCandidate.Program.read cell w) - matrixOfTensor (TreeCandidate.Program.read energy w)) := by
  simp only [residualView, addMatrixMaps_at, subtractMatrixMaps_at]

end
end AlpogeBuckmaster.Translation.AssemblyElimination
