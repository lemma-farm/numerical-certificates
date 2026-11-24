import Translation.AssemblyEliminationTurnedPoly
import Translation.AssemblyEliminationBandProjection

namespace AlpogeBuckmaster.Translation.AssemblyCellBlocks.Packed
open NumericalCertificates ComplexNode TreeCandidate.Program CellPolynomials AssemblyElimination
open Breakdown.CertCell Assembly Breakdown.CellCert.CellAnalysis
open private addMap addMap_at scalarMap scalarMap_at from Translation.AssemblyEliminationTurnedPoly
open private pad from Translation.AssemblyEliminationFields
open private BandSource.read from Translation.AssemblyEliminationBandProjection
noncomputable section

private abbrev toCoeff (a : Tensor (PolyTensor d)) : Coeff d := fun i j => a (pairCoord i j)
private def scalarCoord : Coord [] := fun i => Fin.elim0 i

private def negativeScalar : TensorMap [R0] [C0] :=
  tensorMap [x] =>
    letTensor z : C0 := ∑ᵀ over [x] => Expr.toComplex (-x);
    yieldTensors [z]

private theorem negativeScalar_at (a : Values P R0) (w : Tensor P) :
    TreeCandidate.Program.read (a.pipeMaps negativeScalar) w scalarCoord =
      -(TreeCandidate.Program.read a w scalarCoord : ℂ) := by
  rw [read_pipeMaps]
  let _ : Unique (Coord []) := ⟨⟨scalarCoord⟩,fun i => funext fun j => Fin.elim0 j⟩
  change (∑ p : Coord [], ((-TreeCandidate.Program.read a w p : ℝ) : ℂ)) = _
  rw [Fintype.sum_unique, Complex.ofReal_neg]
  rfl

def sourcePolyView (potential pairing : Fin 12 → Values P (PolyTensor d)) (lo hi : Values P R0)
    (m : ℤ) (j : Fin 9) : Values P (PolyTensor (d+1)) :=
  turnedPoly (fun s => addMap (potential s) (pairing s)) lo hi m j

theorem sourcePolyView_at (potential pairing : Fin 12 → Values P (PolyTensor d)) (lo hi : Values P R0)
    (m : ℤ) (j : Fin 9) (w : Tensor P) (box : CellBox) (nonzero : m ≠ 0) (turn : m^2 ≠ 1)
    (left : TreeCandidate.Program.read lo w = fun _ => box.r₁)
    (right : TreeCandidate.Program.read hi w = fun _ => box.r₂) :
    toCoeff (TreeCandidate.Program.read (sourcePolyView potential pairing lo hi m j) w) =
      turned box m (fun s => toCoeff (TreeCandidate.Program.read (potential s) w) +
        toCoeff (TreeCandidate.Program.read (pairing s) w)) j := by
  funext x z
  change TreeCandidate.Program.read (turnedPoly (fun s => addMap (potential s) (pairing s)) lo hi m j)
    w (pairCoord x z) = _
  rw [turnedPoly_at _ _ _ _ _ _ _ nonzero turn left right]
  congr 2
  funext s i h
  exact addMap_at _ _ _ i h

/-- Exact coefficient subtraction used both by the band-energy form and by
the zero-slack residual. -/
def errorPolyView (source : Values P (PolyTensor (d+1))) (band : Values P (PolyTensor d))
    (weight : Values P R0) : Values P (PolyTensor (d+1)) :=
  addMap source (scalarMap (weight.pipeMaps negativeScalar) (band.pipeMaps (resizePoly d false)))

theorem errorPolyView_at (source : Values P (PolyTensor (d+1))) (band : Values P (PolyTensor d))
    (weight : Values P R0) (w : Tensor P) :
    toCoeff (TreeCandidate.Program.read (errorPolyView source band weight) w) =
      toCoeff (TreeCandidate.Program.read source w) -
        (TreeCandidate.Program.read weight w scalarCoord : ℂ) • pad (toCoeff (TreeCandidate.Program.read band w)) := by
  funext x z
  change TreeCandidate.Program.read (errorPolyView source band weight) w (pairCoord x z) = _
  rw [errorPolyView, addMap_at, scalarMap_at]
  have h := negativeScalar_at weight w
  unfold scalarCoord at h
  rw [h, read_pipeMaps, resizePoly_at false]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, neg_mul, sub_eq_add_neg]
  rfl

end
end AlpogeBuckmaster.Translation.AssemblyCellBlocks.Packed
