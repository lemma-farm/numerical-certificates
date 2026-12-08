import Translation.AssemblyRowFunctionalNativeProjectionProgramBulk
import Translation.AssemblyCellLayerProjectionReplay

namespace AlpogeBuckmaster.Translation.AssemblyCellBlocks

open NumericalCertificates Breakdown.CertCell Assembly
open Breakdown.CellCert.CellAnalysis
open ComplexNode (CMat)
open InstanceDataPins (Coefficients)
open TreeCandidate.Program (read)
open TreeGauge (EntriesVanish)
open AssemblyRows AssemblyRows.ProjectionProgram
noncomputable section

variable {D : CellLayerData k C u m} {R : CellCalculus.CellCalculusEntry D}
variable {L : Axes D R} {W : Tables L}
variable {actuator : Fin D.mesh.count → ℕ → ℝ → Breakdown.Space → Breakdown.Space}
local notation "A" => decodeAssembly L W actuator

/-- Connect the native projection residuals of one column to the actual cell-layer bulk identity.
The source coefficients may come directly from the compiled row-cross contraction. -/
theorem bulkTailColumn_of_native_passes {P : TensorTy} {degree : Fin D.mesh.count → ℕ}
    (degrees : CrossDegreeBounds A degree) (mesh : IsCellMesh D.mesh)
    (K : Fin D.mesh.count) (i : Fin ((A).blocks K).rowCount) (ι : D.mesh.resolved K) (j : Fin 12)
    (source : TensorMap [P] [Coefficients d]) (low : TensorMap [P] [AssemblyGamma.PolyColumns 1 1 e])
    (inverse : TensorMap [P] [CMat (powerCount e) (powerCount e)])
    (bulk : TensorMap [P] [Coefficients t]) (walls : TensorMap [P] Walls) (w : Tensor P)
    (axis : Bool) (hAxis : axis = decide ((D.mesh.box K).r₁ = 0))
    (hWalls : walls.eval (.cons w .nil) = wallValues (D.mesh.box K))
    (hDegree : e = projectedDegree R K ι.val (decide (j.val < 9)))
    (hSource : ∀ p ∈ (D.mesh.box K).rect,
      (referenceTablePoly d (read source w)).eval (D.mesh.box K) p = rowCrossTest D K ((A).blocks K) i ι.val p j)
    (hBulk : referenceTablePoly t (read bulk w) = tailPoly L W K i ι.val j)
    (normal : EntriesVanish (read (normalMap (weightedSourceMap source walls axis) low walls axis) w))
    (inv : EntriesVanish (read (inverseMap (d := e) inverse walls axis) w))
    (bulkCheck : EntriesVanish (read (bulkMap (weightedSourceMap source walls axis) low bulk walls) w))
    (p : ℝ × ℝ) (hp : p ∈ (D.mesh.box K).rect) :
    (tailPoly L W K i ι.val j).eval (D.mesh.box K) p =
      (bulkRadius (D.mesh.box K) p : ℂ) * rowCrossTest D K ((A).blocks K) i ι.val p j -
        rowTailProjection A K i ι.val j p := by
  let box := D.mesh.box K
  let f := tailSourcePoly degrees K i ι j
  have sourceEval (p' : ℝ × ℝ) (hp' : p' ∈ box.rect) :
      AssemblyGamma.atPoint p' (AssemblyGamma.polynomialColumns
        (read (weightedSourceMap source walls axis) w) 0 0) = f.eval box p' := by
    rw [weightedSourceMap_at source walls w box hWalls, hSource p' hp',
      tailSourcePoly_eval degrees mesh K i ι j p' hp']
    by_cases h : (D.mesh.box K).r₁ = 0 <;> simp [hAxis, bulkRadius, CellBox.IsAxis, h]
  have projected := projectedBulk_of_pass (weightedSourceMap source walls axis) low inverse bulk walls w
    box (mesh.box_valid K) axis hAxis hWalls f _ sourceEval
    (tailSourcePoly_ae degrees mesh K i ι j).symm normal inv bulkCheck p hp
  rw [hBulk, tailSourcePoly_eval degrees mesh K i ι j p hp, hDegree] at projected
  simpa [box, rowTailProjection, projectedDegree] using projected

end
end AlpogeBuckmaster.Translation.AssemblyCellBlocks
