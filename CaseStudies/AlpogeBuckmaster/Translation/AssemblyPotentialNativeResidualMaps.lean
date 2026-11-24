import Translation.AssemblyPotentialNativeMomentKernel
import Translation.AssemblyPotentialNativePortGram
import Translation.AssemblyEliminationSchurProgram

namespace AlpogeBuckmaster.Translation.AssemblyPotential
open NumericalCertificates RealNode ComplexNode Matrix TreeCandidate.Program
open Breakdown.CertCell Breakdown.CellCert.CellAnalysis CellCalculus Assembly
open AssemblyGamma
open AssemblyElimination (matrixTable)
open AssemblyRows (rowRealMap rowMulMap)
open CellReductionCredit (ScalarMap scalarAt constant constant_eval)
open private wallArgs from Translation.AssemblyPotentialNativeNormal
open private momentMatrix from Translation.AssemblyPotentialKept
open private scaleMatrix combineMatrix sumMatrices from Translation.AssemblyPotentialNativeMomentKernel
noncomputable section

private theorem scaleMatrix_at (a : ScalarMap P) (M : Values P (CMat n n))
    (w : Tensor P) (o : Coord [n,n]) :
    TreeCandidate.Program.read (scaleMatrix a M) w o =
      (scalarAt a w : ℂ) * TreeCandidate.Program.read M w o := by
  simp [scaleMatrix]

private theorem combineMatrix_at (sub : Bool) (a b : Values P (CMat n n))
    (w : Tensor P) (o : Coord [n,n]) :
    TreeCandidate.Program.read (combineMatrix sub a b) w o =
      if sub then TreeCandidate.Program.read a w o - TreeCandidate.Program.read b w o
      else TreeCandidate.Program.read a w o + TreeCandidate.Program.read b w o := by
  rw [combineMatrix,read_pairKernel,NativeTensor.combine_eval]

private theorem sumMatrices_at {I : Type} [Fintype I] (f : I → Values P (CMat n n))
    (w : Tensor P) (o : Coord [n,n]) :
    TreeCandidate.Program.read (sumMatrices f) w o = ∑ i, TreeCandidate.Program.read (f i) w o := by
  simp [sumMatrices, List.map_map, Function.comp_def]

private theorem matrixTable_at {I : Type} (ix : I ≃ Fin n) (A : Matrix I I ℂ) (i j : I) :
    matrixTable ix A (pairCoord (ix i) (ix j)) = A i j := by
  change A (ix.symm (ix i)) (ix.symm (ix j)) = _
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]

variable {D : CellLayerData k U e m} {R : CellCalculusEntry D}
  {L : AssemblyCellBlocks.Axes D R} {Q : CouplingEntries D R}

private def keptGroupMap (v : MomentViews P L Q) (K : Fin D.mesh.count)
    (walls : TensorMap [P] Walls) (scale : Fin (Q.potential K).groupCount → ScalarMap P) :
    Values P (CMat (L.cell K).vars (L.cell K).vars) :=
  sumMatrices fun g => scaleMatrix (scale g)
    (sumMatrices fun ι : D.mesh.resolved K =>
      if ι.val ∈ (Q.potential K).groupModes g then
        keptMomentMap (v.kept K (.group g ι)) walls
      else NativeTensor.zero)

/-- The raw kept residual recomputes each weighted moment before subtracting
the actual port and certified kept matrices. -/
def MomentViews.keptResidualMap (v : MomentViews P L Q) (K : Fin D.mesh.count)
    (walls : TensorMap [P] Walls) (port kept : Values P (CMat (L.cell K).vars (L.cell K).vars))
    (scale : Fin (Q.potential K).groupCount → ScalarMap P) :
    Values P (CMat (L.cell K).vars (L.cell K).vars) :=
  let J := fun term => keptMomentMap (v.kept K term) walls
  let amount := combineMatrix false (sumMatrices fun ι => sumMatrices fun j => J (.upper ι j))
    (scaleMatrix (constant 2) (sumMatrices fun ι => sumMatrices fun j => J (.mixed ι j)))
  let deductions := [sumMatrices (fun ι => J (.localPart ι)), sumMatrices (fun ι => J (.absorb ι)),
    port, keptGroupMap v K walls scale, sumMatrices (fun ι => J (.error ι)),
    sumMatrices (fun ι => J (.long ι)), sumMatrices (fun ι => J (.high ι)), kept]
  deductions.foldl (combineMatrix true) amount

set_option maxHeartbeats 1200000 in
theorem MomentViews.keptResidualMap_at (v : MomentViews P L Q) (w : Tensor P) (K : Fin D.mesh.count)
    (walls : TensorMap [P] Walls) (port kept : Values P (CMat (L.cell K).vars (L.cell K).vars))
    (scale : Fin (Q.potential K).groupCount → ScalarMap P) (A : AssemblyEntry D R)
    (valid : IsCellBox (D.mesh.box K)) (wallEq : walls.eval (.cons w .nil) = wallArgs (D.mesh.box K))
    (portEq : port.eval (.cons w .nil) = .cons (matrixTable (L.var K) (Q.potential K).portForm) .nil)
    (keptEq : kept.eval (.cons w .nil) = .cons (matrixTable (L.var K) (A.blocks K).potentialKept) .nil)
    (scaleEq : ∀ g, scalarAt (scale g) w = (Q.potential K).groupBalance g)
    (i j : CellVars D R K) :
    TreeCandidate.Program.read (v.keptResidualMap K walls port kept scale) w
        (pairCoord (L.var K i) (L.var K j)) =
      keptResidual A Q (v.keptPolys w) K i j := by
  let o := pairCoord (L.var K i) (L.var K j)
  have momentAt (term : KeptTerm Q K) :
      TreeCandidate.Program.read (keptMomentMap (v.kept K term) walls) w o =
        momentMatrix (D.mesh.box K) (v.keptPolys w K term) i j := by
    unfold TreeCandidate.Program.read
    rw [keptMomentMap_eval v w K term walls valid wallEq]
    exact matrixTable_at (L.var K) _ i j
  have port_at : TreeCandidate.Program.read port w o = (Q.potential K).portForm i j := by
    unfold TreeCandidate.Program.read
    rw [portEq]
    exact matrixTable_at (L.var K) _ i j
  have kept_at : TreeCandidate.Program.read kept w o = (A.blocks K).potentialKept i j := by
    unfold TreeCandidate.Program.read
    rw [keptEq]
    exact matrixTable_at (L.var K) _ i j
  have groupAt (g : Fin (Q.potential K).groupCount) (ι : D.mesh.resolved K) :
      TreeCandidate.Program.read (if ι.val ∈ (Q.potential K).groupModes g then
        keptMomentMap (v.kept K (.group g ι)) walls else NativeTensor.zero) w o =
      (if ι.val ∈ (Q.potential K).groupModes g then
        momentMatrix (D.mesh.box K) (v.keptPolys w K (.group g ι)) else 0) i j := by
    split_ifs <;> simp only [momentAt,NativeTensor.zero_eval,Matrix.zero_apply]
  change TreeCandidate.Program.read (v.keptResidualMap K walls port kept scale) w o = _
  unfold MomentViews.keptResidualMap keptResidual keptGroupMap
  simp only [List.foldl_cons,List.foldl_nil,combineMatrix_at,ite_true,Bool.false_eq_true,ite_false,sumMatrices_at,
    scaleMatrix_at,constant_eval,Complex.ofReal_ofNat,Int.cast_ofNat,port_at,kept_at,
    momentAt,scaleEq,groupAt,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,
    smul_eq_mul,Matrix.sum_apply]

/-- The raw port residual is a sum of tail Gram matrices scaled by the
matching strain or velocity balance for each port. -/
def MomentViews.portResidualMap (v : MomentViews P L Q) (K : Fin D.mesh.count)
    (walls : TensorMap [P] Walls) (axis : Bool)
    (port : Values P (CMat (L.cell K).vars (L.cell K).vars))
    (invBalance : D.mesh.resolved K → Fin 12 → ScalarMap P) :
    Values P (CMat (L.cell K).vars (L.cell K).vars) :=
  combineMatrix true port (sumMatrices fun ι => sumMatrices fun j =>
    scaleMatrix (invBalance ι j) (portGramMap (v.port K ι j) (v.projection K ι j) walls axis))

theorem MomentViews.portResidualMap_at (v : MomentViews P L Q) (w : Tensor P) (K : Fin D.mesh.count)
    (walls : TensorMap [P] Walls) (axis : Bool)
    (port : Values P (CMat (L.cell K).vars (L.cell K).vars))
    (invBalance : D.mesh.resolved K → Fin 12 → ScalarMap P) (valid : IsCellBox (D.mesh.box K))
    (wallEq : walls.eval (.cons w .nil) = wallArgs (D.mesh.box K))
    (boundary : axis = decide ((D.mesh.box K).r₁ = 0))
    (portEq : port.eval (.cons w .nil) = .cons (matrixTable (L.var K) (Q.potential K).portForm) .nil)
    (balance : ∀ ι (j : Fin 12), scalarAt (invBalance ι j) w =
      (if j.val < 9 then (Q.potential K).strainBalance ι.val else (Q.potential K).velBalance ι.val)⁻¹)
    (i j : CellVars D R K) :
    TreeCandidate.Program.read (v.portResidualMap K walls axis port invBalance) w
      (pairCoord (L.var K i) (L.var K j)) =
    portResidual Q (v.portPolys w) K i j := by
  let o := pairCoord (L.var K i) (L.var K j)
  have port_at : TreeCandidate.Program.read port w o = (Q.potential K).portForm i j := by
    unfold TreeCandidate.Program.read
    rw [portEq]
    exact matrixTable_at (L.var K) _ i j
  change TreeCandidate.Program.read (v.portResidualMap K walls axis port invBalance) w o = _
  unfold MomentViews.portResidualMap portResidual portCost
  simp only [combineMatrix_at,ite_true,sumMatrices_at,scaleMatrix_at,port_at,balance,
    Matrix.sub_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
    o, MomentViews.portGramMap_at v w K _ _ walls axis valid wallEq boundary i j]

end
end AlpogeBuckmaster.Translation.AssemblyPotential
