import Translation.AssemblyEliminationMatrixProgram
import Translation.AssemblyEliminationTurnedPoly

namespace AlpogeBuckmaster.Translation.AssemblyCellBlocks.Packed
open NumericalCertificates ComplexNode TreeCandidate.Program CellPolynomials AssemblyElimination
open Breakdown.CertCell CellCalculus CellCalculusRecord Assembly
open Breakdown.CellCert.CellAnalysis
noncomputable section

abbrev BoxWalls := [R0,R0,R0,R0]

private def wallsOf (B : CellBox) : Tuple Tensor BoxWalls :=
  .cons (fun _ => B.r₁) (.cons (fun _ => B.r₂) (.cons (fun _ => B.z₁) (.cons (fun _ => B.z₂) .nil)))

private def lowWall (w : TensorMap [P] BoxWalls) : Values P R0 :=
  w.pipeMaps (.ret (.cons .here .nil))

private def highWall (w : TensorMap [P] BoxWalls) : Values P R0 :=
  w.pipeMaps (.ret (.cons (.next .here) .nil))

def pairOnCell (a : Values P (PolyTensor d)) (b : Values P (PolyTensor e)) (walls : TensorMap [P] BoxWalls) :
    Values P C0 :=
  ((a.pairMaps b).pairMaps walls).pipeMaps (polynomialPair d e)

private abbrev toCoeff (a : Tensor (PolyTensor d)) : Coeff d := fun i j => a (pairCoord i j)

theorem pairOnCell_at (a : Values P (PolyTensor d)) (b : Values P (PolyTensor e))
    (walls : TensorMap [P] BoxWalls) (w : Tensor P) (B : CellBox)
    (wall_eq : walls.eval (.cons w .nil) = wallsOf B) (o : Coord []) :
    TreeCandidate.Program.read (pairOnCell a b walls) w o =
      polynomialPairing B (ofCoeff (toCoeff (TreeCandidate.Program.read a w)))
        (ofCoeff (toCoeff (TreeCandidate.Program.read b w))) := by
  unfold pairOnCell TreeCandidate.Program.read
  rw [TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval, wall_eq, TensorMap.pairMaps_eval, readTuple, readTuple]
  exact polynomialPair_eval (TreeCandidate.Program.read a w) (TreeCandidate.Program.read b w) B o

private theorem mesh_box_cast {M N : CellMesh} (same : M = N) (K : Fin N.count) :
    M.box (K.cast (congrArg CellMesh.count same).symm) = N.box K := by
  subst N
  rfl

end
end AlpogeBuckmaster.Translation.AssemblyCellBlocks.Packed
