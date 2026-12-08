import Certificate.ReductionDefectEnergy
import Auxiliary.DefectEnergy
import Translation.ReductionScalarBudgets
import Translation.ReductionScalarsChecks

namespace AlpogeBuckmaster.Translation.ReductionDefectEnergy

open NumericalCertificates RealNode ComplexNode Breakdown Breakdown.CertCell Breakdown.CellLayerSystem
open Breakdown.CellReduction.Instantiation MeasureTheory
open ReductionAdjoint (Layout)
open AdjointDefectEnclosure (sampleArgs sampleVector)
open private one baseArgs_eval pull_mem from Translation.AppendBlock
open private shiftInput_eval from Translation.CellConstants
open private knot_fits from Auxiliary.ShiftMesh
open private scalarCoord from Auxiliary.AdjointDefectEnclosure
open scoped ENNReal
noncomputable section

def baseData (s : Layout n) (w : Tensor (Data s)) : Tensor (ReductionScalarBudgets.Data s) :=
  AppendBlock.baseData (m s+2) w

abbrev shapeData (s : Layout n) (w : Tensor (Data s)) :=
  ReductionScalars.shapeData s (ReductionScalarBudgets.baseData s (baseData s w))

abbrev shift (s : Layout n) := (ReductionScalars.shape s).rowShift.shift

abbrev shiftData (s : Layout n) (w : Tensor (Data s)) :=
  CertificateScalars.shiftTable (ReductionScalars.shape s) (shapeData s w)

theorem shift_eval (s : Layout n) (w : Tensor (Data s)) :
    (shiftInput s).eval (.cons w .nil) = .cons (shiftData s w) .nil := by
  unfold shiftInput
  rw [TensorMap.pipeMaps_eval, one ((baseInput s).eval _)]
  change (((AppendBlock.prefixMap (ReductionScalarBudgets.prefixWidth s) 2).pipeMaps
    (ReductionScalarBudgets.shapeView s)).pipeMaps (ShapeCandidate.shiftInput (ReductionScalars.shape s))).eval
      (.cons (baseData s w) .nil) = _
  rw [TensorMap.pipeMaps_eval, TensorMap.pipeMaps_eval, one ((AppendBlock.prefixMap _ 2).eval _),
    one ((ReductionScalarBudgets.shapeView s).eval _)]
  change (ShapeCandidate.shiftInput (ReductionScalars.shape s)).eval
    (.cons (DefectBudgetCandidate.shapeData _ (ReductionScalarBudgets.shapeView s) (baseData s w)) .nil) = _
  rw [ReductionScalarBudgets.shapeView_eval, shiftInput_eval]
  rfl

private theorem bound_eval (s : Layout n) (w : Tensor (Data s)) (o : Coord []) :
    (AdjointDefectEnclosure.read (bound s) w) o =
      AppendBlock.blockData (ReductionScalarBudgets.prefixWidth s) (baseData s w) (vecCoord 0) := by
  unfold AdjointDefectEnclosure.read bound
  rw [TensorMap.pipeMaps_eval, TensorMap.pipeMaps_eval, one ((baseInput s).eval _)]
  change (ShiftEnclosure.readAt (.here : Slot [Vec 2] _) 0).eval
    ((AppendBlock.suffixMap (ReductionScalarBudgets.prefixWidth s) 2).eval (.cons (baseData s w) .nil)) o = _
  rw [one ((AppendBlock.suffixMap (ReductionScalarBudgets.prefixWidth s) 2).eval _),
    ShiftEnclosure.readAt_eval]
  rfl

attribute [local irreducible] Region.Mem

def baseWitness (s : Layout n) (eval : Eval s) (w : (certificate s eval).witness) :
    (ReductionScalarBudgets.certificate s).witness :=
  ⟨baseData s w.val, fun x hp => by
    have args := baseArgs_eval (a := prefixWidth s) (b := m s+2) w.val x
    have h := w.property x ((pull_mem _ _ _ _ _ _ args).mpr hp)
    exact (pull_mem _ _ _ _ _ _ args).mp ((Region.inter_mem _ _ _ _).mp h).1⟩

private def tests (s : Layout n) (ε : Tensor R0) (z : Tensor (Vec (parameters s)))
    (σ : Tensor R0) (y : Tensor (Vec 3)) : Tuple Tensor (Tests s) :=
  .cons ε (.cons (fun _ => 0) (.cons (fun _ => 0) (.cons (fun _ => 0)
    (.cons z (.cons σ (.cons y (.cons (fun _ => 0) .nil)))))))

private theorem prefix_premise (s : Layout n) (w : Tensor (ReductionScalarBudgets.Data s))
    (x : Tuple Tensor (Tests s)) (h : ∀ o : Coord [], 0 < x.get .here o) :
    (ReductionScalarBudgets.certificate s).premise.Mem w x :=
  (pull_mem _ _ _ _ _ _ (baseArgs_eval (a := ReductionScalarBudgets.prefixWidth s) (b := 2) w x)).mpr
    (ReductionScalars.premise_of_pos s (ReductionScalarBudgets.baseData s w) x h)

private def energyWitness (s : Layout n) (eval : Eval s) (w : (certificate s eval).witness) :
    (AdjointDefectEnclosure.energyCertificate (energyLayout s eval)).witness := by
  refine ⟨w.val, ?_⟩
  intro x hp
  cases x with | cons ε x =>
  cases x with | cons z x =>
  cases x with | cons σ x =>
  cases x with | cons y x =>
  cases x
  have hε : ∀ o : Coord [], 0 < ε o := by
    unfold Region.Mem at hp
    exact hp.1
  let xs := tests s ε z σ y
  have hp' := prefix_premise s (baseData s w.val) xs hε
  have hc := w.property xs ((pull_mem _ _ _ _ _ _
    (baseArgs_eval (a := prefixWidth s) (b := m s+2) w.val xs)).mpr hp')
  have hcheck := ((Region.inter_mem _ _ _ _).mp hc).2
  have query_eval : (query s).eval (.cons w.val xs) =
      .cons w.val (.cons ε (.cons z (.cons σ (.cons y .nil)))) := rfl
  exact (pull_mem _ _ _ _ _ _ query_eval).mp hcheck

private def shiftWitness (s : Layout n) (eval : Eval s) (w : (certificate s eval).witness) :
    (ShiftEnclosure.certificate (shift s)).witness :=
  let v := ReductionScalarBudgets.baseWitness s (baseWitness s eval w)
  CertificateScalars.shiftWitness (ReductionScalars.shape s) (ReductionScalars.scalarWitness s v)

private theorem shiftWitness_value (s : Layout n) (eval : Eval s) (w : (certificate s eval).witness) :
    (shiftWitness s eval w).val = shiftData s w.val := by
  let v := ReductionScalarBudgets.baseWitness s (baseWitness s eval w)
  let sv := ReductionScalars.scalarWitness s v
  exact (CertificateScalars.shiftWitness_value (ReductionScalars.shape s) sv).trans
    (congrArg (CertificateScalars.shiftTable (ReductionScalars.shape s)) (ReductionScalars.scalarWitness_value s v))

theorem knot_geometry (s : Layout n) (eval : Eval s) (w : (certificate s eval).witness) :
    let a := vectorEntry (AdjointDefectEnclosure.read (knots s) w.val)
    a 0 = 0 ∧ ∀ j < m s+1, a j < a (j+1) := by
  let uw := shiftWitness s eval w
  have heq : uw.val = shiftData s w.val := shiftWitness_value s eval w
  have knots_at : AdjointDefectEnclosure.read (knots s) w.val =
      (ShiftEnclosure.slice (.here : Slot [ShiftEnclosure.Data (shift s)] _) (ShiftEnclosure.offKnot (shift s))).eval
        (.cons uw.val .nil) := by
    unfold AdjointDefectEnclosure.read knots
    rw [TensorMap.pipeMaps_eval, shift_eval, heq]
    rfl
  obtain ⟨_,zero,ordered,_⟩ := ShiftEnclosure.mesh_geometry (shift s) uw.val
    (ShiftEnclosure.mesh_of_witness (shift s) uw.val uw.property)
  have hentry (j : ℕ) (hj : j < m s+2) :
      vectorEntry (AdjointDefectEnclosure.read (knots s) w.val) j =
        ShiftEnclosure.packedEntry uw.val (ShiftEnclosure.offKnot (shift s)) j := by
    rw [vectorEntry, dite_eq_left hj, knots_at]
    exact ShiftEnclosure.slice_packedEntry _ _ _ (knot_fits (shift s)) ⟨j,hj⟩
  refine ⟨(hentry 0 (by omega)).trans zero, ?_⟩
  intro j hj
  rw [hentry j (by omega), hentry (j+1) (by omega)]
  exact ordered j hj

def parameter (s : Layout n) (w : Tensor (Data s)) (z : Fin (parameters s) → ℝ) : Fin (parameters s) → ℝ :=
  fun i => ((ShiftEnclosure.projectSeed (shift s)).eval
    (.cons (shiftData s w) (.cons (fun u => z (u 0)) .nil))).get .here (vecCoord i)

private theorem sampled (s : Layout n) (eval : Eval s) (w : Tensor (Data s))
    (z : Fin (parameters s) → ℝ) (σ : ℝ) (y : Space) :
    sampleVector (energyLayout s eval) w z σ y =
      WithLp.toLp 2 (fun i =>
        (eval.eval (sampleArgs (baseData s w) (parameter s w z) σ y)).get .here (vecCoord i)) := by
  have p : ((ShiftEnclosure.projectSeed (shift s)).eval
      (.cons (shiftData s w) (.cons (fun u => z (u 0)) .nil))) =
      .cons (fun u => parameter s w z (u 0)) .nil := by
    rw [one ((ShiftEnclosure.projectSeed (shift s)).eval _)]
    congr 1
  have args : (projectedSample s eval).eval (sampleArgs w z σ y) =
      eval.eval (sampleArgs (baseData s w) (parameter s w z) σ y) := by
    simp only [projectedSample, TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval]
    change eval.eval ((((baseInput s).eval (.cons w .nil)).append
      ((ShiftEnclosure.projectSeed (shift s)).eval
        (((shiftInput s).eval (.cons w .nil)).append (.cons (fun u => z (u 0)) .nil)))).append
      (.cons (fun _ => σ) (.cons (ShiftEnclosure.vectorTensor y) .nil))) = _
    rw [one ((baseInput s).eval _), shift_eval]
    erw [p]
    rfl
  unfold sampleVector
  change WithLp.toLp 2 (fun i => ((projectedSample s eval).eval (sampleArgs w z σ y)).get .here (vecCoord i)) = _
  rw [args]

/-- Each admissible point is realized by a seed of the actual finite projector. -/
theorem parameter_surjective (s : Layout n) (eval : Eval s) (w : (certificate s eval).witness)
    (d : ExtendedCertificateData (parameters s)) :
    Set.range (parameter s w.val) =
      (ShiftEnclosure.withParameters (shift s) (shiftData s w.val) d).params := by
  let uw := shiftWitness s eval w
  have heq : uw.val = shiftData s w.val := shiftWitness_value s eval w
  have hp := ShiftEnclosure.range_projectSeed (shift s) uw
  rw [heq] at hp
  exact hp

/-- The remaining field link identifies the candidate's actual derivative
evaluation with the paper defect almost everywhere on each spatial slice. -/
def Evaluates (s : Layout n) (eval : Eval s) (w : Tensor (Data s))
    (d : ExtendedCertificateData (parameters s)) : Prop :=
  ∀ q ∈ d.params, ∀ σ ∈ Set.Icc (0 : ℝ) 1, ∀ᵐ y : Space ∂volume,
    WithLp.toLp 2 (fun i => (eval.eval (sampleArgs (baseData s w) q σ y)).get .here (vecCoord i)) =
      d.defect q σ y

private theorem defect_bound_of_layout (s : Layout n) (eval : Eval s) (w : (certificate s eval).witness)
    (d : ExtendedCertificateData (parameters s))
    (params : Set.range (parameter s w.val) = d.params)
    (cap : ∀ q, AdjointDefectEnclosure.cap (energyLayout s eval) w.val = d.defectBound q)
    (heval : Evaluates s eval w.val d) :
    ∀ q ∈ d.params, periodLIntegral (fun σ y => ‖d.defect q σ y‖^2) ≤ ENNReal.ofReal (d.defectBound q^2) := by
  intro q hq
  have hq' : q ∈ Set.range (parameter s w.val) := params.symm ▸ hq
  obtain ⟨z,hz⟩ := hq'
  let L := energyLayout s eval
  let W := energyWitness s eval w
  obtain ⟨zero,ordered⟩ := knot_geometry s eval w
  have density (σ : ℝ) (hσ : σ ∈ Set.Icc (0 : ℝ) 1) :
      ∀ᵐ y ∂volume, ‖d.defect q σ y‖^2 ≤ ‖sampleVector L W.val z σ y‖^2 := by
    filter_upwards [heval q hq σ hσ] with y hey
    change _ ≤ ‖sampleVector (energyLayout s eval) w.val z σ y‖^2
    rw [sampled s eval w.val z σ y, hz, hey]
  have h := AdjointDefectEnclosure.period_energy_ae L W z (fun σ y => ‖d.defect q σ y‖^2) zero ordered density
  have hc : AdjointDefectEnclosure.cap L W.val = d.defectBound q := cap q
  rwa [hc] at h

private theorem overlay_params (s : RowActuators.Layout n) (shape : Tensor (ShapeCandidate.Data s))
    (w : Tensor (DefectBudgetCandidate.Data a))
    (D : CellLayerData s.rowShift.shift.chart.parameters C nE nM)
    (d : ExtendedCertificateData s.rowShift.shift.chart.parameters) :
    (DefectBudgetCandidate.withBounds w (CertificateScalars.installData s shape D).cert).params =
      (ShiftEnclosure.withParameters s.rowShift.shift (CertificateScalars.shiftTable s shape) d).params :=
  rfl

private theorem decoded_params (s : Layout n) (w : Tensor (Data s)) (reps : Finset (ℤ × ℤ))
    (D : CellLayerData (parameters s) C nE nM) (count : D.mesh.count = n) (B : ReductionEntries (parameters s))
    (d : ExtendedCertificateData (parameters s)) :
    (ReductionScalarBudgets.decodedData s (baseData s w) reps D count B).cert.params =
      (ShiftEnclosure.withParameters (shift s) (shiftData s w) d).params := by
  let E := ReductionScalars.coreData s (ReductionScalarBudgets.baseData s (baseData s w)) reps D count B
  exact overlay_params (ReductionScalars.shape s) (shapeData s w) (baseData s w) E d

private theorem decoded_bound (s : Layout n) (eval : Eval s) (w : Tensor (Data s)) (reps : Finset (ℤ × ℤ))
    (D : CellLayerData (parameters s) C nE nM) (count : D.mesh.count = n) (B : ReductionEntries (parameters s))
    (q : Fin (parameters s) → ℝ) :
    AdjointDefectEnclosure.cap (energyLayout s eval) w =
      (ReductionScalarBudgets.decodedData s (baseData s w) reps D count B).cert.defectBound q := by
  change (AdjointDefectEnclosure.read (bound s) w) scalarCoord =
    AppendBlock.blockData (ReductionScalarBudgets.prefixWidth s) (baseData s w) (vecCoord 0)
  exact bound_eval s w scalarCoord

/-- Integrate the checked radial envelope on the decoded defect, sharing the
parameter domain, knots and norm cap of the existing candidate. -/
theorem defect_l2_of_witness (s : Layout n) (eval : Eval s) (w : (certificate s eval).witness)
    (reps : Finset (ℤ × ℤ)) (D : CellLayerData (parameters s) C nE nM)
    (count : D.mesh.count = n) (B : ReductionEntries (parameters s)) :
    let d := (ReductionScalarBudgets.decodedData s (baseData s w.val) reps D count B).cert
    Evaluates s eval w.val d →
    ∀ q ∈ d.params, periodLIntegral (fun σ y => ‖d.defect q σ y‖^2) ≤ ENNReal.ofReal (d.defectBound q^2) := by
  intro d heval
  have params : Set.range (parameter s w.val) = d.params :=
    (parameter_surjective s eval w d).trans (decoded_params s w.val reps D count B d).symm
  exact defect_bound_of_layout s eval w d params (decoded_bound s eval w.val reps D count B) heval

end
end AlpogeBuckmaster.Translation.ReductionDefectEnergy
