import Certificate.CellLeafScalarProgram
import Translation.CellLeafMargins
import Translation.CellLeafMatrix
import Translation.CellLeafQuery

namespace AlpogeBuckmaster.Translation.CellLeaf
open NumericalCertificates RealNode TensorMap
open Breakdown.CertCell Breakdown.CertCell.CellCalculus Breakdown.CellCert.CellAnalysis
open ModeCover (scalarArgs)
open private withSlack readScalar prepareMargins physicalPoint from Certificate.CellLeafScalarProgram
open private withInputs inputRefs liftRefs withBound from NumericalCertificates.DSL
noncomputable section

private theorem singleton_tuple (out : Tuple Tensor [Q]) : out = .cons (out.get .here) .nil := by
  cases out with | cons entry tail =>
  cases tail
  rfl

def scalarStaticArgs (w : Tensor P) (ε : ℝ) : Tuple Tensor [P,R0] :=
  .cons w (.cons (fun _ => ε) .nil)

private theorem withSlack_eval (a : TensorMap [P] [Q]) (w : Tensor P) (ε : ℝ) :
    (withSlack a).eval (scalarStaticArgs w ε) = .cons (projected a w) (.cons (fun _ => ε) .nil) := by
  rw [withSlack, pairMaps_eval, pipeMaps_eval]
  change (a.eval (.cons w .nil)).append (.cons (a := R0) (fun _ => ε) .nil) = _
  rw [singleton_tuple (a.eval (.cons w .nil))]
  rfl

/-- The two static residual blocks use the decoded floors and the exact local coefficient table. -/
theorem scalarStaticProgram_eval (s : Layout P n) (K : Fin n) (i : (s.mesh.cells K).resolved)
    (w : Tensor P) (ε : ℝ) :
    (scalarStaticProgram s K i).eval (scalarStaticArgs w ε) =
      (floorSigns.eval (floorArgs (floorVector s w K i.1) ε)).append
        ((hermitian (s.field K i).dr (s.field K i).dz).eval
          (hermitianArgs (projected (s.field K i).coefficients w) ε)) := by
  simp only [scalarStaticProgram, pairMaps_eval, pipeMaps_eval, withSlack_eval, floorArgs,
    hermitianArgs, floorVector_of_mem s w K i.1 i.2, resolvedFloors]

theorem scalarStaticProgram_checks (s : Layout P n) (K : Fin n) (i : (s.mesh.cells K).resolved)
    (w : Tensor P)
    (checks : ∀ ε : ℝ, 0 < ε → allPositive [[],[],[12,12,(s.field K i).dr+1,(s.field K i).dz+1]]
      ((scalarStaticProgram s K i).eval (scalarStaticArgs w ε))) :
    (∀ ε : ℝ, 0 < ε → allPositive [[],[]] (floorSigns.eval (floorArgs (floorVector s w K i.1) ε))) ∧
      HermitianChecks (projected (s.field K i).coefficients w) := by
  have pieces (ε : ℝ) (hε : 0 < ε) :=
    (allPositive_append [[],[]] [[12,12,(s.field K i).dr+1,(s.field K i).dz+1]]
      (floorSigns.eval (floorArgs (floorVector s w K i.1) ε))
      ((hermitian (s.field K i).dr (s.field K i).dz).eval
        (hermitianArgs (projected (s.field K i).coefficients w) ε))).1
        (scalarStaticProgram_eval s K i w ε ▸ checks ε hε)
  exact ⟨fun ε hε => (pieces ε hε).1, fun ε hε => (pieces ε hε).2⟩

private theorem readScalar_eval (row : Slot Γ (Vec m)) (i : Fin m) (env : Tuple Tensor Γ) :
    (readScalar row i).eval env = fun _ => env.get row (vecCoord i) := by
  funext o
  exact sum_delta_vector_fin (env.get row) i

theorem wallsAsScalars_eval (walls : TensorMap [P] [Vec 4]) (w : Tensor P) :
    let box := CellLeafQuery.decodeBox walls w
    (wallsAsScalars walls).eval (.cons w .nil) = scalarArgs [box.r₁,box.r₂,box.z₁,box.z₂] := by
  intro box
  simp only [wallsAsScalars, pipeMaps_eval, withInputs, inputRefs, liftRefs, withBound,
    TensorMap.eval, selectTensors, Tuple.get, readScalar_eval]
  rfl

private theorem prepareMargins_eval (f : Tensor (Vec 5)) (c : Tensor (Vec 2))
    (ch : Tensor (Vec 4)) (ε : ℝ) :
    prepareMargins.eval (.cons f (.cons c (.cons ch (.cons (fun _ => ε) .nil)))) =
      scalarArgs [f (vecCoord 0), f (vecCoord 1), c (vecCoord 0), c (vecCoord 1),
        ch (vecCoord 1), ch (vecCoord 2), ch (vecCoord 3), ε] := by
  simp only [prepareMargins, withInputs, inputRefs, liftRefs, withBound, TensorMap.eval,
    selectTensors, Tuple.get, readScalar_eval]
  rfl

def scalarProgramArgs (w : Tensor P) (q : Tensor (Vec k)) (u v ε : ℝ) :
    Tuple Tensor (MarginInputs P k) :=
  .cons w (.cons q (.cons (fun _ => u) (.cons (fun _ => v) (.cons (fun _ => ε) .nil))))

def scalarCoefficientArgs (w : Tensor P) (q : Tensor (Vec k)) (p : ℝ × ℝ) :
    Tuple Tensor [P,Vec k,R0,R0] :=
  .cons w (.cons q (CellLeafQuery.seeds p.1 p.2))

def scalarChargeArgs (w : Tensor P) (p : ℝ × ℝ) : Tuple Tensor [P,R0,R0] :=
  .cons w (CellLeafQuery.seeds p.1 p.2)

private theorem physicalPoint_eval (walls : TensorMap [P] [Vec 4]) (w : Tensor P)
    (q : Tensor (Vec k)) (u v ε : ℝ) :
    let p := CellLeafQuery.point (CellLeafQuery.decodeBox walls w) u v
    (physicalPoint walls).eval (scalarProgramArgs w q u v ε) = CellLeafQuery.seeds p.1 p.2 := by
  intro p
  rw [physicalPoint, pipeMaps_eval, pipeMaps_eval]
  change selectTensors ((CellLeafQuery.query walls).eval (.cons w (CellLeafQuery.seeds u v)))
    (.cons .here (.cons (.next .here) .nil)) = _
  rw [CellLeafQuery.query_eval walls w u v]
  rfl

/-- The composed program feeds the original scalar margin map at the physical query point. -/
theorem scalarProgram_eval (s : Layout P n) (K : Fin n) (i : (s.mesh.cells K).resolved)
    (walls : TensorMap [P] [Vec 4]) (coefficients : TensorMap [P,Vec k,R0,R0] [Vec 2])
    (charges : TensorMap [P,R0,R0] [Vec 4]) (w : Tensor P) (q : Tensor (Vec k)) (u v ε : ℝ) :
    let p := CellLeafQuery.point (CellLeafQuery.decodeBox walls w) u v
    let c := (coefficients.eval (scalarCoefficientArgs w q p)).get .here
    let ch := (charges.eval (scalarChargeArgs w p)).get .here
    (scalarProgram s K i walls coefficients charges).eval (scalarProgramArgs w q u v ε) =
      margins.eval (scalarArgs [(decode s w K).hessFloor i.1, (decode s w K).curlHessFloor i.1,
        c (vecCoord 0), c (vecCoord 1), ch (vecCoord 1), ch (vecCoord 2), ch (vecCoord 3), ε]) := by
  intro p c ch
  simp only [scalarProgram, pipeMaps_eval, pairMaps_eval, physicalPoint_eval]
  let f := (resolvedFloors s K i).eval (.cons w .nil)
  let co := coefficients.eval (scalarCoefficientArgs w q p)
  let cg := charges.eval (scalarChargeArgs w p)
  change margins.eval (prepareMargins.eval (((f.append co).append cg).append
    (.cons (fun _ => ε) .nil))) = _
  rw [singleton_tuple f, singleton_tuple co, singleton_tuple cg]
  change margins.eval (prepareMargins.eval
    (.cons (f.get .here) (.cons c (.cons ch (.cons (fun _ => ε) .nil))))) = _
  rw [prepareMargins_eval]
  have floor : floorVector s w K i.1 = f.get .here := floorVector_of_mem s w K i.1 i.2
  simp only [decode]
  rw [floor]

attribute [local irreducible] scalarProgram margins

/-- Positivity on the packed program recovers the scalar margins at any point of the cell. -/
theorem scalarProgram_checks (s : Layout P n) (K : Fin n) (i : (s.mesh.cells K).resolved)
    (walls : TensorMap [P] [Vec 4]) (coefficients : TensorMap [P,Vec k,R0,R0] [Vec 2])
    (charges : TensorMap [P,R0,R0] [Vec 4]) (w : Tensor P) (q : Tensor (Vec k))
    (p : ℝ × ℝ) (hp : p ∈ (CellLeafQuery.decodeBox walls w).rect)
    (coef : ModeCoefficients) (ch : ModeCharges)
    (hCoef : let c := (coefficients.eval (scalarCoefficientArgs w q p)).get .here
      c (vecCoord 0) = coef.hess ∧ c (vecCoord 1) = coef.curlHess)
    (hCharge : let c := (charges.eval (scalarChargeArgs w p)).get .here
      c (vecCoord 1) = ch.product i.1 p ∧ c (vecCoord 2) = ch.gradient i.1 p ∧
        c (vecCoord 3) = ch.length i.1 p)
    (checks : ∀ u v ε : ℝ, 0 < ε → allPositive [[],[],[],[],[]]
      ((scalarProgram s K i walls coefficients charges).eval (scalarProgramArgs w q u v ε))) :
    ∀ ε : ℝ, 0 < ε → allPositive [[],[],[],[],[]]
      (margins.eval (marginArgs (decode s w K) i.1 coef ch p ε)) := by
  obtain ⟨u,v,point_eq⟩ := CellLeafQuery.exists_point _ hp
  intro ε hε
  have passed := checks u v ε hε
  rw [scalarProgram_eval s K i walls coefficients charges w q u v ε] at passed
  rw [point_eq] at passed
  dsimp only at hCoef hCharge
  obtain ⟨hHess, hCurlHess⟩ := hCoef
  obtain ⟨hProduct, hGradient, hLength⟩ := hCharge
  rw [hHess, hCurlHess, hProduct, hGradient, hLength] at passed
  exact passed

end
end AlpogeBuckmaster.Translation.CellLeaf
