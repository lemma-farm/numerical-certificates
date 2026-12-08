import Translation.CellReductionCoefficientRows
import Translation.CoefficientCoverDomains

namespace AlpogeBuckmaster.Translation.CellReduction
open NumericalCertificates RealNode ComplexNode Breakdown Breakdown.CertCell
open Breakdown.CellCert.GivenFields (ChartParams)
open CoefficientEnclosure (CoverTableLayout CoverCoefficients coefficientArgs)
open CellCalculusRecord (FiniteLayout project projection_tuple)
noncomputable section

private def coefficientVectorMap : TensorMap CoverCoefficients [Vec 5] :=
  tensorMap [a,b,c,d,e] =>
    letTensor out : Vec 5 := ∑ᵀ (i) over [a,b,c,d,e] =>
      δ[i,0]*a + δ[i,1]*b + δ[i,2]*c + δ[i,3]*d + δ[i,4]*e;
    yieldTensors [out]

private theorem coefficientVectorMap_eval (c : ModeCoefficients) :
    coefficientVectorMap.eval (coefficientArgs c) =
      .cons (fun o => ![c.hess,c.curlHess,c.curl,c.strain,c.velocity] (o 0)) .nil := by
  let gate (i j : ℤ) : ℝ := ((if i-j=0 then 1 else 0 : ℤ) : ℝ)
  change Tuple.cons (F := Tensor) (a := Vec 5) (fun o : Coord [5] =>
    ∑ a : Coord [], ∑ b : Coord [], ∑ d : Coord [], ∑ e : Coord [], ∑ f : Coord [],
      (gate (o 0).val 0 * c.hess + gate (o 0).val 1 * c.curlHess +
       gate (o 0).val 2 * c.curl + gate (o 0).val 3 * c.strain + gate (o 0).val 4 * c.velocity)) .nil = _
  congr 1
  funext o
  generalize o 0 = i
  fin_cases i <;> norm_num [gate, Coord]

/-- Read the leaf coefficient rows from the same five columns tested by
the lower coefficient enclosure. -/
def coverRows {S : RowShift.Layout n} (a : CoverTableLayout width n layout)
    (tables : TensorMap [P] [CVec width]) : ResolvedCoefficientRows P S :=
  fun K ι => tables.pipeMaps ((a.resolvedMap K ι).pipeMaps coefficientVectorMap)

theorem resolvedCoefficient_coverRows {S : RowShift.Layout n} (a : CoverTableLayout width n layout)
    (tables : TensorMap [P] [CVec width]) (w : Tensor P) (K : Fin n) (ι : (S.mesh.cells K).resolved) :
    resolvedCoefficient (coverRows a tables : ResolvedCoefficientRows P S) w K ι = a.resolvedAt (project tables w) K ι := by
  let c := a.resolvedAt (project tables w) K ι
  have he :
      ((coverRows a tables : ResolvedCoefficientRows P S) K ι).eval (.cons w .nil) =
        .cons (fun o => ![c.hess,c.curlHess,c.curl,c.strain,c.velocity] (o 0)) .nil := by
    rw [coverRows, TensorMap.pipeMaps_eval, projection_tuple tables, TensorMap.pipeMaps_eval,
      CoefficientEnclosure.CoverTableLayout.resolvedMap_eval, coefficientVectorMap_eval]
  change ModeCoefficients.mk (project ((coverRows a tables : ResolvedCoefficientRows P S) K ι) w (vecCoord 0))
    (project ((coverRows a tables : ResolvedCoefficientRows P S) K ι) w (vecCoord 1))
    (project ((coverRows a tables : ResolvedCoefficientRows P S) K ι) w (vecCoord 2))
    (project ((coverRows a tables : ResolvedCoefficientRows P S) K ι) w (vecCoord 3))
    (project ((coverRows a tables : ResolvedCoefficientRows P S) K ι) w (vecCoord 4)) = c
  unfold project
  rw [he]
  cases c
  rfl

/-- Updating the cover with the installed leaf rows keeps its coefficient
entry exactly when both read the same table. -/
theorem coverWithResolvedRows_from_table_eq {S : RowShift.Layout n} (l : FiniteLayout P S k)
    {layout : ModeCoverLabels.Layout e m} (a : CoverTableLayout width n layout) (tables : TensorMap [P] [CVec width]) (w : Tensor P)
    (D : CellLayerData k C e m) (same : l.toLayout.mesh w = D.mesh) (chart : ChartParams) :
    let A := (a.reindex (congrArg CellMesh.count same).symm).decode (D := D) (project tables w) chart
    coverWithResolvedRows l (coverRows a tables) w D same A = A := by
  intro A
  let rows : ResolvedCoefficientRows P S := coverRows a tables
  have equal : (coverWithResolvedRows l rows w D same A).resolvedLow = A.resolvedLow := by
    funext K ι
    unfold coverWithResolvedRows
    dsimp only
    split
    next hi =>
      let J : Fin n := K.cast (congrArg CellMesh.count same).symm
      change resolvedCoefficient (coverRows a tables : ResolvedCoefficientRows P S) w J ⟨ι.val, hi⟩ =
        a.resolvedAt (project tables w) J ι.val
      exact resolvedCoefficient_coverRows a tables w J ⟨ι.val, hi⟩
    next _ => rfl
  exact congrArg (fun f => {A with resolvedLow := f}) equal

end
end AlpogeBuckmaster.Translation.CellReduction
