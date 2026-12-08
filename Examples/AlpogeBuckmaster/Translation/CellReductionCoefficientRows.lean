import Translation.CellReductionCharges
import Translation.CellLeafCoefficientBounds
import Translation.CoefficientEnclosureConditions
import Auxiliary.RadialTables

namespace AlpogeBuckmaster.Translation.CellReduction
open NumericalCertificates RealNode Breakdown.CertCell Breakdown.CertCell.CellCalculus
open Breakdown.CellCert.CellAnalysis
open CellCalculusRecord (FiniteLayout project projection_tuple)
open private mesh_at from Translation.CellReductionCharges
noncomputable section

set_option maxHeartbeats 1000000

variable {P : TensorTy} {n k : ℕ} {s : RowShift.Layout n}

/-- The five coefficients used in the leaf tests are read in the same order
as the lower bounds in the coefficient enclosure. -/
abbrev ResolvedCoefficientRows (P : TensorTy) (s : RowShift.Layout n) :=
  ∀ K, (s.mesh.cells K).resolved → TensorMap [P] [Vec 5]

/-- A resolved coefficient row is read from the appended real cell data. -/
def packedResolvedCoefficientRows (base : InstanceData.Reduction.Layout n width c e m)
    (extra : ℕ) (offset : ∀ K : Fin n,
      ((InstanceData.Reduction.rowLayout base).rowShift.mesh.cells K).resolved → ℕ) :
    ResolvedCoefficientRows (Data base extra) (InstanceData.Reduction.rowLayout base).rowShift :=
  fun K i => (AppendBlock.suffixMap (instanceWidth base) extra).pipeMaps (tensorMap [data] =>
    letTensor out : Vec 5 := ShiftEnclosure.slice data (offset K i);
    yieldTensors [out])

def resolvedCoefficient (rows : ResolvedCoefficientRows P s) (w : Tensor P)
    (K : Fin n) (i : (s.mesh.cells K).resolved) : ModeCoefficients :=
  let t := project (rows K i) w
  ⟨t (vecCoord 0), t (vecCoord 1), t (vecCoord 2), t (vecCoord 3), t (vecCoord 4)⟩

private def rowSlice (row : TensorMap [P] [Vec 5]) (size offset : ℕ) :
    TensorMap (CellLeafProgram.CoeffQuery P k) [Vec size] :=
  let input : TensorMap (CellLeafProgram.CoeffQuery P k) [P] := .ret (.cons .here .nil)
  let slice : TensorMap [Vec 5] [Vec size] :=
    tensorMap [t] =>
      letTensor out : Vec size := ShiftEnclosure.slice t offset;
      yieldTensors [out]
  input.pipeMaps (row.pipeMaps slice)

private theorem rowSlice_eval (row : TensorMap [P] [Vec 5]) (w : Tensor P)
    (q : Tensor (Vec k)) (p : ℝ × ℝ) {size offset : ℕ} (h : offset + size ≤ 5) (j : Fin size) :
    ((rowSlice row size offset).eval (CellLeaf.scalarCoefficientArgs w q p)).get .here (vecCoord j) =
      project row w (vecCoord ⟨offset + j.val, by omega⟩) := by
  unfold rowSlice
  rw [TensorMap.pipeMaps_eval]
  change ((row.pipeMaps _).eval (.cons w .nil)).get .here _ = _
  rw [TensorMap.pipeMaps_eval, projection_tuple]
  exact ShiftEnclosure.slice_eval .here (.cons (project row w) .nil) offset h j

def resolvedCoefficientFields (rows : ResolvedCoefficientRows P s) : CoefficientFields P s k where
  hessian K i := rowSlice (rows K i) 2 0
  lower K i := rowSlice (rows K i) 3 2

/-- The enclosure and the leaf both use the same witness projections at
resolved labels. The enclosure also has separate rows at band labels. -/
def coverWithResolvedRows (l : FiniteLayout P s k) (rows : ResolvedCoefficientRows P s)
    (w : Tensor P) (D : CellLayerData k C e m) (same : l.toLayout.mesh w = D.mesh)
    {layout : ModeCoverLabels.Layout e m} (A : CoefficientEnclosure.CoverData D layout) :
    CoefficientEnclosure.CoverData D layout :=
  { A with
    resolvedLow := fun K i =>
      let index := K.cast (congrArg CellMesh.count same).symm
      if hi : i.val ∈ (s.mesh.cells index).resolved then resolvedCoefficient rows w index ⟨i.val, hi⟩
      else A.resolvedLow K i }

theorem coverWithResolvedRows_decode (l : FiniteLayout P s k) (rows : ResolvedCoefficientRows P s)
    (w : Tensor P) (D : CellLayerData k C e m) (same : l.toLayout.mesh w = D.mesh)
    {layout : ModeCoverLabels.Layout e m} (A : CoefficientEnclosure.CoverData D layout)
    (cls : layout.Bucket → C) (K : Fin D.mesh.count) (i : (s.mesh.cells
      (K.cast (congrArg CellMesh.count same).symm)).resolved) :
    ((coverWithResolvedRows l rows w D same A).decode cls).resolvedLow K i =
      resolvedCoefficient rows w (K.cast (congrArg CellMesh.count same).symm) i := by
  have resolved : i.val ∈ D.mesh.resolved K := (mesh_at same K).2 ▸ i.property
  let j : CoefficientEnclosure.ResolvedLabel D K := ⟨i.val, Finset.mem_union_left _ resolved⟩
  change (coverWithResolvedRows l rows w D same A).resolvedLowAt K j = _
  rw [CoefficientEnclosure.CoverData.resolvedLowAt_eq]
  exact dite_eq_left i.property

theorem recordLeafChecks_of_resolvedRows (l : FiniteLayout P s k)
    (domain : Region P [Vec k]) (rows : ResolvedCoefficientRows P s)
    (ch : ChargeFields P) (b : BasisFields P n) (w : Tensor P)
    (passed : (recordPrograms l domain (resolvedCoefficientFields rows) ch b).Checked w)
    (D : CellLayerData k C e m) (same : l.toLayout.mesh w = D.mesh)
    {layout : ModeCoverLabels.Layout e m} (A : CoefficientEnclosure.CoverData D layout)
    (cls : layout.Bucket → C)
    (checks : CoefficientConditions D ((coverWithResolvedRows l rows w D same A).decode cls))
    (q : Fin k → ℝ) (hq : q ∈ D.cert.params)
    (admits : domain.Mem w (.cons (CellLeafProgram.parameterTensor q) .nil))
    (K : Fin D.mesh.count) :
    let index := K.cast (congrArg CellMesh.count same).symm
    let box := (l.toLayout.mesh w).box index
    CellLeaf.Checks l.leaf w index box
      (ModeCoefficients.ofPieces (D.pieces q) (D.cert.period q) (D.bounds q) D.cert.weightFn D.azimuthOrder)
      ((l.charges w).modeCharges index box) := by
  intro index box
  let low (i : CellMesh.Key) (_ : ℝ × ℝ) : ModeCoefficients :=
    if hi : i ∈ (s.mesh.cells index).resolved then resolvedCoefficient rows w index ⟨i, hi⟩
    else ⟨0,0,0,0,0⟩
  have checked := recordLeafChecks l domain (resolvedCoefficientFields rows) ch b w passed q admits index low ?_ ?_
  · refine checked.mono ?_
    intro i hi p hp
    have inD : i ∈ D.mesh.resolved K := (mesh_at same K).2 ▸ hi
    have atD : p ∈ (D.mesh.box K).rect := (mesh_at same K).1 ▸ hp
    have le := checks.resolved_valid q hq K i (Finset.mem_union_left _ inD) p atD
    rw [coverWithResolvedRows_decode l rows w D same A cls K ⟨i, hi⟩] at le
    have lowAt : low i p = resolvedCoefficient rows w index ⟨i, hi⟩ := dite_eq_left hi
    change CoefficientEnclosure.CoefficientsLE (low i p) _
    rw [lowAt]
    exact le
  · intro i p _
    simp only [low, dite_eq_left i.property, resolvedCoefficientFields, resolvedCoefficient]
    exact ⟨rowSlice_eval _ w _ p (by decide) 0, rowSlice_eval _ w _ p (by decide) 1⟩
  · intro i p _
    simp only [low, dite_eq_left i.property]
    rw [show (resolvedCoefficientFields rows : CoefficientFields P s k).lower index i = rowSlice (rows index i) 3 2 from rfl]
    generalize h : (rowSlice (rows index i) 3 2).eval (CellLeaf.scalarCoefficientArgs w
      (CellLeafProgram.parameterTensor q) p) = t
    cases t with
    | cons v rest =>
      cases rest
      congr 1
      funext u
      have hu : vecCoord (u 0) = u := by
        funext j
        exact Fin.cases rfl (fun t => Fin.elim0 t) j
      let c := resolvedCoefficient rows w index i
      have entry (j : Fin 3) :
          project (rows index i) w (vecCoord ⟨2 + j.val, by omega⟩) =
            CellLeafBounds.triple c.curl c.strain c.velocity (vecCoord j) := by
        fin_cases j <;> rfl
      have atU := rowSlice_eval (rows index i) w (CellLeafProgram.parameterTensor q) p
        (by decide : 2 + 3 ≤ 5) (u 0)
      rw [h, hu] at atU
      exact atU.trans ((entry (u 0)).trans (congrArg (CellLeafBounds.triple c.curl c.strain c.velocity) hu))

end
end AlpogeBuckmaster.Translation.CellReduction
