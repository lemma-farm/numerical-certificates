import Translation.CellReductionChargeCertificate
import Translation.ModeCover
import Auxiliary.ComplexCoordinates
import Auxiliary.FarFieldValues

namespace AlpogeBuckmaster.Translation.ModeCoverCellCharges

open NumericalCertificates RealNode Breakdown.CertCell Breakdown.CertCell.TailBand
open ModeCover ModeCoverLabels EntryChargeData Breakdown.CellCert.CellAnalysis
open private withVars from NumericalCertificates.DSL
open private sumPositions from NumericalCertificates.Real
open CellCalculusRecord (FiniteLayout)
open ComplexNode.CoordinateEvaluation (sum_gate)

variable {t : RowShift.Layout n}
noncomputable section

/-- Singleton buckets read the class of their only label. Every other bucket
uses the fallback row when all explicit charge keys are exceptions. -/
def bucketRow (keys : Fin modes ↪ Label) (s : Layout e m) : s.Bucket → Fin (modes+1)
  | .inl ι => classRow keys ι
  | .inr _ => 0

theorem classRow_eq (keys : Fin modes ↪ Label) (s : Layout e m)
    (named : ∀ j, keys j ∈ s.exceptions) (b : s.Bucket) (ι : Label) (h : ι ∈ s.modes b) :
    classRow keys ι = bucketRow keys s b := by
  cases b with
  | inl a =>
    rw [s.mem_modes_exception a ι |>.mp h]
    rfl
  | inr axial =>
    apply classRow_default
    rintro ⟨j,rfl⟩
    exact (s.mem_modes_tail axial (keys j) |>.mp h).1 (named j)

/-- This condition is checked using the finite layout and carries no
numerical samples. -/
def dictionaryCheck (keys : Fin modes ↪ Label) (s : Layout e m) : Region P T :=
  let valid := decide (∀ j, keys j ∈ s.exceptions)
  ⟨[[]], .bind (t := R0) (∑ᵀ over [] => if valid then 1 else 0) (.ret (.cons .here .nil))⟩

theorem dictionary_of_mem (keys : Fin modes ↪ Label) (s : Layout e m) (w : Tensor P)
    (xs : Tuple Tensor T) (h : (dictionaryCheck keys s).Mem w xs) : ∀ j, keys j ∈ s.exceptions := by
  by_contra no
  have z := h.1 (fun i => i.elim0)
  simp [withVars, Step.eval, Expr.eval, no, Tuple.get, sumPositions] at z

private def value (d : Tables cells modes) (K : Fin cells) (B : CellBox) (row : Fin (modes+1))
    (field : Fin 7) (p : Plane) :=
  fieldValue (d.corners K) row field B.r₁ B.r₂ B.z₁ B.z₂ p

def entryCharges (d : Tables cells modes) (K : Fin cells) (B : CellBox) (row : Fin (modes+1)) :
    EntryCharges where
  strain := value d K B row 0
  meanGrad := value d K B row 1
  waveGrad := value d K B row 2
  length := value d K B row 3
  curlCharge := value d K B row 4
  gradCharge := value d K B row 5
  velCharge := value d K B row 6
  stretchConst := d.stretch K (vecCoord row)

theorem entryCharges_eq (d : Tables cells modes) (K : Fin cells) (B : CellBox)
    (s : Layout e m) (named : ∀ j, d.keys j ∈ s.exceptions) (b : s.Bucket)
    (ι : Label) (h : ι ∈ s.modes b) :
    d.entryCharges K B ι = entryCharges d K B (bucketRow d.keys s b) := by
  change entryCharges d K B (classRow d.keys ι) = entryCharges d K B (bucketRow d.keys s b)
  rw [classRow_eq _ s named b ι h]

private def readStretch (row : Fin n) : TensorMap [Vec n] [R0] :=
  tensorMap [v] =>
    letTensor out : R0 := ∑ᵀ over [v[i] as x] => δ[i,.integer row.val]*x;
    yieldTensors [out]

private theorem readStretch_eval (row : Fin n) (v : Tensor (Vec n)) :
    (readStretch row).eval (.cons v .nil) = scalarArgs [v (vecCoord row)] := by
  change scalarArgs [∑ i : Coord [n], (ComplexNode.CoordinateEvaluation.gate (i 0) row : ℝ) * v i] = _
  have h : (∑ i : Coord [n], (ComplexNode.CoordinateEvaluation.gate (i 0) row : ℝ) * v i) = v (vecCoord row) := by
    rw [NumericalCertificates.sumVector]
    change (∑ i : Fin n, (ComplexNode.CoordinateEvaluation.gate i row : ℝ)*v (vecCoord i)) = _
    have symm (i : Fin n) : ComplexNode.CoordinateEvaluation.gate i row =
        ComplexNode.CoordinateEvaluation.gate row i := by
      simp only [ComplexNode.CoordinateEvaluation.gate_eq,eq_comm (a := i) (b := row)]
    simpa only [symm,mul_comm] using sum_gate (fun i : Fin n => v (vecCoord i)) row
  exact congrArg (fun x : ℝ => (Tuple.cons (fun _ => x) .nil : Tuple Tensor [R0])) h

def chargeMap (l : FiniteLayout P t k) (K : Fin n) (row : Fin (l.chargeRows+1)) :
    TensorMap [P,R0,R0] [R0,R0,R0,R0,R0,R0,R0,R0] :=
  let head : TensorMap [P,R0,R0] [P] := .ret (.cons .here .nil)
  let stretch := (head.pipeMaps (l.chargeStretch K)).pipeMaps (readStretch row)
  let field j := fieldOnInput row j (l.chargeCorners K) (l.toLayout.endpoints K)
  stretch.pairMaps ((field 0).pairMaps ((field 1).pairMaps ((field 2).pairMaps
    ((field 3).pairMaps ((field 4).pairMaps ((field 5).pairMaps (field 6)))))))

theorem chargeMap_eval (l : FiniteLayout P t k) (K : Fin n) (row : Fin (l.chargeRows+1))
    (w : Tensor P) (p : Plane) :
    let B := (l.toLayout.mesh w).box K
    let ec := entryCharges (l.charges w) K B row
    (chargeMap l K row).eval (FarField.planeInput w p) =
      scalarArgs [ec.stretchConst,ec.strain p,ec.meanGrad p,ec.waveGrad p,ec.length p,
        ec.curlCharge p,ec.gradCharge p,ec.velCharge p] := by
  intro B ec
  have field_eq (j : Fin 7) :
      (fieldOnInput row j (l.chargeCorners K) (l.toLayout.endpoints K)).eval
        (FarField.planeInput w p) = scalarArgs [value (l.charges w) K B row j p] := by
    exact fieldOnInput_eval _ _ _ _ w _ B.r₁ B.r₂ B.z₁ B.z₂ p
      (CellCalculusRecord.projection_tuple _ w) (l.toLayout.endpoints_eq w K)
  simp only [chargeMap, TensorMap.pairMaps_eval, TensorMap.pipeMaps_eval, field_eq]
  have head : (TensorMap.ret (.cons .here .nil) : TensorMap [P,R0,R0] [P]).eval
      (FarField.planeInput w p) = .cons w .nil := rfl
  rw [head, CellCalculusRecord.projection_tuple (l.chargeStretch K) w, readStretch_eval]
  rfl

theorem covers (l : FiniteLayout P t k) (w : Tensor P) (mesh : IsCellMesh (l.toLayout.mesh w))
    (checks : (l.charges w).Checks (l.toLayout.mesh w).resolved)
    (s : Layout e m) (named : ∀ j, l.chargeKey j ∈ s.exceptions)
    (K : Fin n) (b : s.Bucket) (active : ∃ ι, ι ∈ s.modes b) :
    let d := l.charges w
    let B := (l.toLayout.mesh w).box K
    (entryCharges d K B (bucketRow d.keys s b)).Covers (d.modeCharges K B) (s.modes b) (B.rect ∩ halfPlane) := by
  intro d B
  obtain ⟨ι,hι⟩ := active
  refine ⟨?_,?_⟩
  · rw [← entryCharges_eq d K B s named b ι hι]
    exact d.stretch_nonneg (l.toLayout.mesh w) checks K ι
  · intro ξ hξ p hp
    rw [← entryCharges_eq d K B s named b ξ hξ]
    have lb := (d.length_bounds (l.toLayout.mesh w) checks K (mesh.box_valid K) ξ hp.1).1
    exact ⟨le_rfl,le_rfl,le_rfl,rfl,(inv_pos.mpr (d.cap_pos (l.toLayout.mesh w) checks K)).trans_le lb⟩

end
end AlpogeBuckmaster.Translation.ModeCoverCellCharges
