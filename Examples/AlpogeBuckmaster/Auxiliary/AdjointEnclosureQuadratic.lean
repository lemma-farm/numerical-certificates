import Auxiliary.AdjointEnclosureData

namespace AlpogeBuckmaster.Translation.AdjointEnclosure
open NumericalCertificates RealNode Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape
open private activeFlag cubicFlag from Auxiliary.AdjointBounds
noncomputable section

private theorem coord_eq (u : Coord [k]) : vecCoord (u 0) = u := by
  funext j
  exact Fin.cases rfl (fun i => Fin.elim0 i) j

private theorem flag_eval (s : ShiftEnclosure.Layout) (u : Coord [s.chart.parameters]) :
    ShiftEnclosure.adjointFlags s u = (if s.adjoint (u 0) then 1 else 0) :=
  coord_eq u ▸ ShiftEnclosure.adjointFlags_eval s (u 0)

private theorem decoded_weight (s : Layout n) (w : Tensor (Data s)) (reps : Finset (ℤ × ℤ))
    (D : CellLayerData (count s) C nE nM) (countEq : D.mesh.count = n) (F : GivenShapeEntry (count s)) :
    (decodedData s w reps D countEq F).cert.weight =
      ShiftEnclosure.packedEntry (shiftTable s w) 0 ScalarField.weight.column := by
  let base := AdjointCandidate.baseData s.base (baseData s w)
  let adj := AdjointShape.withAdjointData (adjoints s) (AdjointCandidate.adjointData s.base (baseData s w)) D
  let ambient := ShapeValues.withShapeValues (shift s) (ShapeCandidate.shapeData s.base.base base) reps adj
  exact (RowActuators.partialData_shapeFields s.base.base (ShapeCandidate.baseData s.base.base base)
    ambient countEq F).1

/-- The scalar test uses the row flags, weight and bounds from the decoded candidate. -/
theorem quadraticArgs_eval (s : Layout n) (w : Tensor (Data s)) (reps : Finset (ℤ × ℤ))
    (D : CellLayerData (count s) C nE nM) (countEq : D.mesh.count = n) (F : GivenShapeEntry (count s))
    (σ : ℝ) (y : Space) (ε : ℝ) :
    (quadraticArgs s).eval (sampled s w ε σ y) =
      Adjoint.quadraticArguments (decodedData s w reps D countEq F).cert (quadraticNumbers s w) ε := by
  let d := (decodedData s w reps D countEq F).cert
  let q := quadraticNumbers s w
  let a := ShiftEnclosure.adjointFlags (shift s)
  let c := ShiftEnclosure.adjointFlags { shift s with adjoint := s.cubic }
  let slot : Slot (Sample s) (ShiftEnclosure.Data (shift s)) := .next .here
  let weight := (ShiftEnclosure.readAt slot ScalarField.weight.column).eval (sampled s w ε σ y)
  have hweight : weight = fun _ => d.weight := by
    funext o
    exact (ShiftEnclosure.readAt_eval slot _ (sampled s w ε σ y) o).trans (decoded_weight s w reps D countEq F).symm
  have hset : d.adjointSet = AdjointShape.activeSet (adjoints s) :=
    AdjointCandidate.decoded_activeSet s.base (baseData s w) reps D countEq F
  have ha : a = fun u => activeFlag d (u 0) := by
    funext u
    let j : Fin (count s) := u 0
    refine (flag_eval (shift s) u).trans ?_
    have member : j ∈ d.adjointSet ↔ (shift s).adjoint j = true := by
      rw [hset]
      change j ∈ Finset.univ.filter (fun i => (shift s).adjoint i = true) ↔ (shift s).adjoint j = true
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change (if (shift s).adjoint j = true then (1 : ℤ) else 0) = if j ∈ d.adjointSet then 1 else 0
    simp only [member]
  have hc : c = fun u => cubicFlag q (u 0) := funext fun u =>
    flag_eval { shift s with adjoint := s.cubic } u
  have hn : sizes s w = fun u => q.sizeNum (u 0) := funext fun u =>
    congrArg (sizes s w) (coord_eq u).symm
  have hq : adjointQuad s w = fun u => d.adjointQuad (u 0) := funext fun u =>
    congrArg (adjointQuad s w) (coord_eq u).symm
  change Tuple.cons a (.cons c (.cons (sizes s w) (.cons (adjointQuad s w)
    (.cons weight (.cons (fun _ => ε) .nil))))) = Adjoint.quadraticArguments d q ε
  rw [ha, hc, hn, hq, hweight]
  rfl

end
end AlpogeBuckmaster.Translation.AdjointEnclosure
