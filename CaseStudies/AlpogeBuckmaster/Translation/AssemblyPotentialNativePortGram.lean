import Translation.AssemblyPotentialNativeMomentKernel
import Translation.AssemblyPotentialNativeMomentMatrix
import Translation.AssemblyGammaNativeTail
import Translation.AssemblyGammaNativeTensor

namespace AlpogeBuckmaster.Translation.AssemblyPotential
open NumericalCertificates RealNode ComplexNode PlaneJoins Matrix TreeCandidate.Program
open Breakdown.CertCell Breakdown.CellCert.CellAnalysis CellCalculus Assembly
open AssemblyGamma
open private wallArgs from Translation.AssemblyPotentialNativeNormal
open private coeff3 from Translation.AssemblyPotentialNativeMoments
open private singleComponent from Translation.AssemblyPotentialNativeMomentKernel
noncomputable section

private theorem singleComponent_at (a : Values P (PortColumns n d)) (w : Tensor P)
    (i : Fin n) (u v : Fin (d+1)) :
    TreeCandidate.Program.read (singleComponent a) w (coeffCoord 0 i u v) =
      TreeCandidate.Program.read a w (coeff3 i u v) := by
  rw [singleComponent, NativeTensor.tabulate_eval, NativeTensor.entry_eval]
  rfl

theorem portGramMap_at (field : Values P (PortColumns n d)) (projection : Values P (PortColumns n e))
    (walls : TensorMap [P] Walls) (axis : Bool) (w : Tensor P) (box : CellBox) (valid : IsCellBox box)
    (wallEq : walls.eval (.cons w .nil) = wallArgs box)
    (boundary : axis = decide (box.r₁ = 0)) (i j : Fin n) :
    TreeCandidate.Program.read (portGramMap field projection walls axis) w (pairCoord i j) =
      finiteGram box (AssemblyGamma.lineWeight box)
        (fun u => radialHat box * physical (fun a b => TreeCandidate.Program.read field w (coeff3 u a b)) -
          physical (fun a b => TreeCandidate.Program.read projection w (coeff3 u a b)))
        (fun u => radialHat box * physical (fun a b => TreeCandidate.Program.read field w (coeff3 u a b)) -
          physical (fun a b => TreeCandidate.Program.read projection w (coeff3 u a b))) i j := by
  let tail := ((singleComponent field).pairMaps (singleComponent projection)).pipeMaps (tailColumns 1 n d e (!axis))
  let t := TreeCandidate.Program.read tail w
  have tail_eq (u : Fin n) :
      polynomialColumns t 0 u = radialHat box *
        physical (fun a b => TreeCandidate.Program.read field w (coeff3 u a b)) -
          physical (fun a b => TreeCandidate.Program.read projection w (coeff3 u a b)) := by
    unfold polynomialColumns t
    simp_rw [tail, read_pairKernel]
    rw [tailColumns_physical]
    simp only [singleComponent_at]
    by_cases h : box.r₁ = 0 <;> simp [boundary,radialHat,h]
  have win : (if axis then MvPolynomial.X 0 else 1 : Poly) = AssemblyGamma.lineWeight box := by
    by_cases h : box.r₁ = 0 <;> simp [boundary,AssemblyGamma.lineWeight,h]
  unfold TreeCandidate.Program.read
  rw [portGramMap,TensorMap.pipeMaps_eval,TensorMap.pairMaps_eval,TensorMap.pairMaps_eval,wallEq,
    readTuple tail w]
  change ((crossGram _ _ _ _ axis).eval (crossGramInputs t t box)).get .here (pairCoord i j) = _
  rw [crossGram_eval _ _ _ valid, win]
  change vectorGram box (AssemblyGamma.lineWeight box) (polynomialColumns t) (polynomialColumns t) i j = _
  have ht := funext tail_eq
  simp only [vectorGram, Matrix.sum_apply, Fin.sum_univ_one, ht]
  rfl

variable {D : CellLayerData k U e m} {R : CellCalculusEntry D}
  {L : AssemblyCellBlocks.Axes D R} {Q : CouplingEntries D R}

theorem MomentViews.portGramMap_at (v : MomentViews P L Q) (w : Tensor P) (K : Fin D.mesh.count)
    (ι : D.mesh.resolved K) (s : Fin 12) (walls : TensorMap [P] Walls)
    (axis : Bool) (valid : IsCellBox (D.mesh.box K)) (wallEq : walls.eval (.cons w .nil) = wallArgs (D.mesh.box K))
    (boundary : axis = decide ((D.mesh.box K).r₁ = 0)) (i j : CellVars D R K) :
    TreeCandidate.Program.read (portGramMap (v.port K ι s) (v.projection K ι s) walls axis) w
      (pairCoord (L.var K i) (L.var K j)) =
    finiteGram (D.mesh.box K) (AssemblyGamma.lineWeight (D.mesh.box K))
      ((v.portPolys w).residual K ι s) ((v.portPolys w).residual K ι s) i j := by
  rw [AssemblyPotential.portGramMap_at _ _ _ _ _ _ valid wallEq boundary]
  rfl

end
end AlpogeBuckmaster.Translation.AssemblyPotential
