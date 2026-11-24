import Translation.AssemblyCellCouplingStatic
import Translation.CellLeafScalarProgram
import Translation.CellCalculusRecord

namespace AlpogeBuckmaster.Translation.AssemblyPotential
open NumericalCertificates RealNode ComplexNode Breakdown.CertCell
open Assembly CellCalculus AssemblyCellBlocks
open AssemblyRows (StrictMargins)
open TreeCandidate.Packed (realVector)
open private readScalar from Certificate.CellLeafScalarProgram
open private readScalar_eval from Translation.CellLeafScalarProgram
open private member_of_fold from Auxiliary.CellMesh
open private marginTable from Translation.AssemblyRowFunctionalBudgets
open private withInputs inputRefs liftRefs withBound from NumericalCertificates.DSL
noncomputable section

def strictSlot (j : Fin 6) : Fin 12 := ![0,1,6,7,8,11] j

/-- The six strict scalar tests read the same cell header as the coupling
decoder. -/
def localStrictInputs (data : TensorMap [P] [CVec width]) (offset : ℕ) :
    TensorMap [P] [Vec 12] :=
  data.pipeMaps (realVector offset)

private def strictScalar (data : TensorMap [P] [Vec 12]) (j : Fin 6) : Region P [R0] :=
  let take : TensorMap [Vec 12] [R0] := tensorMap [r] =>
    letTensor positive : R0 := readScalar r (strictSlot j);
    yieldTensors [positive]
  let view : TensorMap [P,R0] [P] := .ret (.cons .here .nil)
  ⟨[[]], view.pipeMaps (data.pipeMaps take)⟩

private def strictRegions (data : Fin n → TensorMap [P] [Vec 12]) : List (Region P [R0]) :=
  (List.finRange n).flatMap fun K => (List.finRange 6).map (strictScalar (data K))

/-- One fixed certificate checks the strictly positive cell-local potential
parameters on the shared candidate. -/
def localStrictCertificate (data : Fin n → TensorMap [P] [Vec 12]) : Certificate P [R0] where
  premise := ⟨[[]], .ret (.cons (.next .here) .nil)⟩
  conclusion := (strictRegions data).foldr Region.inter ⟨[],.ret .nil⟩

private theorem strictScalar_eval (data : TensorMap [P] [Vec 12]) (w : Tensor P) (j : Fin 6) (ε : ℝ) :
    (strictScalar data j).residuals.eval (.cons w (.cons (fun _ => ε) .nil)) =
      .cons (fun _ => CellCalculusRecord.project (Q := Vec 12) data w (vecCoord (strictSlot j))) .nil := by
  simp only [strictScalar,TensorMap.pipeMaps_eval]
  have read : (.ret (.cons .here .nil) : TensorMap [P,R0] [P]).eval
      (.cons w (.cons (fun _ => ε) .nil)) = .cons w .nil := rfl
  rw [read, CellCalculusRecord.projection_tuple data w]
  simp only [withInputs,inputRefs,liftRefs,withBound,TensorMap.eval,selectTensors,Tuple.get,readScalar_eval]

theorem localStrictCertificate_sound (data : Fin n → TensorMap [P] [Vec 12]) (w : Tensor P)
    (checks : IncludedAt w (localStrictCertificate data).premise (localStrictCertificate data).conclusion) :
    ∀ K j, 0 < CellCalculusRecord.project (data K) w (vecCoord (strictSlot j)) := by
  intro K j
  let test : Tuple Tensor [R0] := .cons (fun _ => 1) .nil
  have pre : (localStrictCertificate data).premise.Mem w test := ⟨fun _ => zero_lt_one,trivial⟩
  have belongs : strictScalar (data K) j ∈ strictRegions data :=
    List.mem_flatMap.mpr ⟨K,List.mem_finRange K,List.mem_map.mpr ⟨j,List.mem_finRange j,rfl⟩⟩
  have passed := member_of_fold _ _ _ _ (checks test pre) _ belongs
  change allPositive [[]] ((strictScalar (data K) j).residuals.eval (.cons w (.cons (fun _ => 1) .nil)))
    at passed
  rw [strictScalar_eval] at passed
  exact passed.1 (fun i => Fin.elim0 i)

variable {D : CellLayerData k C e m} {R : CellCalculusEntry D} {L : Axes D R}

theorem strictScalars_of_signs (layout : AssemblyCouplingPacked.Layout P L) (w : Tensor P)
    (K : Fin D.mesh.count)
    (signs : ∀ j, 0 < CellCalculusRecord.project
      (localStrictInputs (layout.data K) (layout.offset K 2)) w (vecCoord (strictSlot j))) :
    let q := (AssemblyCouplingPacked.decode layout w).potential K
    StrictMargins (![q.length,q.epsLength,q.youngCurl,q.youngStrain,q.youngVel,q.longBalance] : Fin 6 → ℝ) := by
  let data := fun K => localStrictInputs (layout.data K) (layout.offset K 2)
  let q := (AssemblyCouplingPacked.decode layout w).potential K
  refine ⟨fun o => ?_,trivial⟩
  change 0 < (![q.length,q.epsLength,q.youngCurl,q.youngStrain,q.youngVel,q.longBalance] : Fin 6 → ℝ)
    ((Fintype.equivFin (Fin 6)).symm (o 0))
  generalize (Fintype.equivFin (Fin 6)).symm (o 0) = j
  have samples := signs j
  have read : (data K).eval (.cons w .nil) =
      .cons (CellCalculusRecord.project (Q := Vec 12) (realVector (layout.offset K 2)) (layout.cell w K)) .nil := by
    simp only [data,localStrictInputs,TensorMap.pipeMaps_eval]
    rw [CellCalculusRecord.projection_tuple (layout.data K) w]
    exact CellCalculusRecord.projection_tuple _ _
  change 0 < ((data K).eval (.cons w .nil)).get (.here : Slot [Vec 12] (Vec 12))
    (vecCoord (strictSlot j)) at samples
  rw [read] at samples
  fin_cases j <;> exact samples

namespace Packed

open AssemblyCellBlocks.Packed CellCalculusRecord
open TreeCandidate.Packed (fieldOffset)

variable {n k : ℕ} {shift : RowShift.Layout n}

/-- The layout fixes every scalar projection before the parent is read. -/
def strictInputs {p : CellPlan n} {vars : Fin n → ℕ} (v : p.Inputs P vars k)
    (K : Fin n) : TensorMap [P] [Vec 12] :=
  localStrictInputs (v.coupling K) (fieldOffset 0 (AssemblyCouplingPacked.fields
    (vars K) (Fintype.card (p.modes K)) (v.couplingCodes K).groups k) 2)

theorem strict_of_pass (l : FiniteLayout P shift k) (w : Tensor P)
    (D : CellLayerData k C e m) (same : l.toLayout.mesh w = D.mesh)
    {p : CellPlan n} (v : p.Inputs P l.rowCount k)
    (checks : IncludedAt w (localStrictCertificate (strictInputs v)).premise
      (localStrictCertificate (strictInputs v)).conclusion) :
    ∀ K, let q := (AssemblyCouplingPacked.decode (v.couplingLayout l w D same) w).potential K
      StrictMargins (![q.length,q.epsLength,q.youngCurl,q.youngStrain,q.youngVel,q.longBalance] : Fin 6 → ℝ) := by
  intro K
  exact strictScalars_of_signs (v.couplingLayout l w D same) w K
    (localStrictCertificate_sound (strictInputs v) w checks (K.cast (congrArg CellMesh.count same).symm))

end Packed

end
end AlpogeBuckmaster.Translation.AssemblyPotential
