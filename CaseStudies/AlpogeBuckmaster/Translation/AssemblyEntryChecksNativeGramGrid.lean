import Translation.TreeGaugeStack
import Translation.AssemblyEntryChecksNativeRowGram
import Auxiliary.TreeGaugeKernel

namespace AlpogeBuckmaster.Translation.AssemblyEntryChecksNative

open NumericalCertificates RealNode ComplexNode TreeCandidate.Program
open CellPolynomials (C0)
open private gateC gateC_eq from Auxiliary.TreeGaugeKernel
noncomputable section
variable {rows cols : ℕ}

def complexEntry (i : Fin rows) (j : Fin cols) : Values (CMat rows cols) C0 :=
  tensorMap [a] =>
    letTensor z : C0 := ∑ᵀ over [a[x,y] as z] => δ[x,.integer i.val] * δ[y,.integer j.val] * z;
    yieldTensors [z]

theorem complexEntry_eval (a : Tensor (CMat rows cols)) (i : Fin rows) (j : Fin cols) (o : Coord []) :
    read (complexEntry i j) a o = a (pairCoord i j) := by
  change (∑ u : Coord [rows,cols], gateC (u 0) i * gateC (u 1) j * a u) = _
  rw [sumMatrix]
  change (∑ x : Fin rows, ∑ y : Fin cols, gateC x i * gateC y j * a (pairCoord x y)) = _
  simp [gateC_eq, ite_mul]

private def scalarPart (imag : Bool) : Values C0 R0 :=
  tensorMap [z] =>
    letTensor u : R0 := ∑ᵀ over [z] => if imag then z.im else z.re;
    yieldTensors [u]

private theorem scalarPart_eval (z : Tensor C0) (imag : Bool) (o : Coord []) :
    read (scalarPart imag) z o = if imag then (z o).im else (z o).re := by
  have coords (a b : Coord []) : a = b := by funext j; exact Fin.elim0 j
  have h :
      read (scalarPart imag) z o = ∑ q : Coord [], if imag then (z q).im else (z q).re := by
    cases imag <;> rfl
  rw [h]
  simp only [coords _ o]
  simp [Coord]

private def joinParts : TensorMap [Mat rows cols, Mat rows cols] [CMat rows cols] :=
  tensorMap [a,b] =>
    letTensor z : CMat rows cols := ∑ᵀ (i,j) over [a[i,j] as x,b[i,j] as y] => Expr.pair x y;
    yieldTensors [z]

private theorem joinParts_eval (a b : Tensor (Mat rows cols)) (i : Fin rows) (j : Fin cols) :
    (joinParts.eval (.cons a (.cons b .nil))).get .here (pairCoord i j) =
      ⟨a (pairCoord i j), b (pairCoord i j)⟩ := by
  change (∑ u : Coord [rows,cols], ∑ v : Coord [rows,cols], (⟨a u, b v⟩ : ℂ) *
    gateC i (u 0) * gateC j (u 1) * gateC i (v 0) * gateC j (v 1)) = _
  simp_rw [sumMatrix]
  change (∑ x : Fin rows, ∑ y : Fin cols, ∑ a' : Fin rows, ∑ b' : Fin cols,
    (⟨a (pairCoord x y), b (pairCoord a' b')⟩ : ℂ) *
      gateC i x * gateC j y * gateC i a' * gateC j b') = _
  simp [gateC_eq, mul_ite]

/-- Assemble a fixed matrix from scalar views of the same input. -/
def complexGrid (f : Fin rows → Fin cols → Values P C0) : Values P (CMat rows cols) :=
  let part (imag : Bool) := TreeGaugePhysical.stackRows fun i =>
    TreeGaugePhysical.stackScalars fun j => (f i j).pipeMaps (scalarPart imag)
  ((part false).pairMaps (part true)).pipeMaps joinParts

theorem complexGrid_eval (f : Fin rows → Fin cols → Values P C0) (w : Tensor P)
    (i : Fin rows) (j : Fin cols) :
    read (complexGrid f) w (pairCoord i j) = read (f i j) w (fun i => i.elim0) := by
  rw [complexGrid, read_pairKernel, joinParts_eval]
  simp only [TreeGaugePhysical.stackRows_read, TreeGaugePhysical.stackScalars_read, read_pipeMaps, scalarPart_eval]
  rfl

end
end AlpogeBuckmaster.Translation.AssemblyEntryChecksNative
