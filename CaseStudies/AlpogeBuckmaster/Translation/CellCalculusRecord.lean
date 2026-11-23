import Translation.CellCalculusRecordCore
import Translation.CellLeafData
import Translation.CellBoxReplayData
import Translation.EntryChargeData
import Translation.EntryChargeDataReplay
import Translation.AssemblyGammaProfiles
import Auxiliary.CellModelSplitZero

namespace AlpogeBuckmaster.Translation.CellCalculusRecord
open NumericalCertificates RealNode ComplexNode
open Breakdown.CertCell CellCalculus
noncomputable section

variable {P : TensorTy} {s : RowShift.Layout n} {k : ℕ}

def Layout.walls (l : Layout P s k) : TensorMap [P] [CellMesh.Data n] :=
  l.rowView.pipeMaps (tensorMap [w] =>
    letTensor rows : RowFamily.Data s.rows := RowShift.rowView s w;
    letTensor walls : CellMesh.Data n := RowFamily.takePrefix rows;
    yieldTensors [walls])

theorem Layout.walls_eq (l : Layout P s k) (w : Tensor P) :
    project l.walls w = RowFamily.meshData s.rows (RowShift.rowData s (l.rowData w)) := by
  unfold project Layout.walls
  rw [TensorMap.pipeMaps_eval]
  rfl

theorem projection_tuple (f : TensorMap [P] [Q]) (w : Tensor P) :
    f.eval (.cons w .nil) = .cons (project f w) .nil := by
  unfold project
  cases f.eval (.cons w .nil) with
  | cons a tail => cases tail; rfl

private def wallEndpoint (K : Fin n) (i : Fin 4) : TensorMap [CellMesh.Data n] [R0] :=
  tensorMap [w] =>
    letTensor out : R0 := CellRows.endpoint w (CellMesh.wall K i);
    yieldTensors [out]

private theorem wallEndpoint_eval (K : Fin n) (i : Fin 4) (w : Tensor (CellMesh.Data n)) :
    (wallEndpoint K i).eval (.cons w .nil) =
      .cons (fun _ => CellMesh.readWall w (CellMesh.wall K i)) .nil := by
  have eq : (CellRows.endpoint (.here : Slot [CellMesh.Data n] _) (CellMesh.wall K i)).eval (.cons w .nil) =
      fun _ => CellMesh.readWall w (CellMesh.wall K i) := by
    funext o
    exact CellRows.endpoint_eval _ _ _ o
  unfold wallEndpoint
  change Tuple.cons (F := Tensor) (a := R0) ((CellRows.endpoint (.here : Slot [CellMesh.Data n] _) _).eval (.cons w .nil)) .nil = _
  rw [eq]

def Layout.endpoints (l : Layout P s k) (K : Fin n) : TensorMap [P] [R0,R0,R0,R0] :=
  l.walls.pipeMaps ((wallEndpoint K 0).pairMaps ((wallEndpoint K 1).pairMaps
    ((wallEndpoint K 2).pairMaps (wallEndpoint K 3))))

theorem Layout.endpoints_eq (l : Layout P s k) (w : Tensor P) (K : Fin n) :
    (l.endpoints K).eval (.cons w .nil) =
      let B := (l.mesh w).box K
      .cons (fun _ => B.r₁) (.cons (fun _ => B.r₂) (.cons (fun _ => B.z₁) (.cons (fun _ => B.z₂) .nil))) := by
  simp only [Layout.endpoints, TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval,
    projection_tuple l.walls w, wallEndpoint_eval, Tuple.append, l.walls_eq]
  rfl

/-- Physical coefficient and scalar tables are all views of the parent
tensor. The shape of each table is fixed by the common row metadata. -/
structure FiniteLayout (P : TensorTy) (s : RowShift.Layout n) (k : ℕ) extends Layout P s k where
  floors : ∀ K : Fin n, ((s.mesh.cells K).resolved.image WeightEnclosure.labelRepresentative) →
    TensorMap [P] [Vec 5]
  leafField : ∀ K : Fin n, (s.mesh.cells K).resolved → CellLeaf.ModeField P
  boxConstants : Fin n → TensorMap [P] [Vec 4]
  boxRowWeight : ∀ K : Fin n, (s.mesh.cells K).tested → TensorMap [P] [R0]
  modelErrors : Fin n → TensorMap [P] [Vec 5]
  longCut : Fin n → ℕ
  chargeRows : ℕ
  chargeKey : Fin chargeRows ↪ ℤ × ℤ
  chargeCorners : Fin n → TensorMap [P] [EntryChargeData.CornerTable (chargeRows+1)]
  chargeStretch : Fin n → TensorMap [P] [Vec (chargeRows+1)]
  chargeCap : Fin n → TensorMap [P] [R0]
  pairLabels : Finset (ℤ × ℤ)
  pairDegree : ℕ
  pairCoefficients : Fin n → TensorMap [P]
    [⟨.complex, [Fintype.card pairLabels,k+k,3,3,pairDegree+1,pairDegree+1]⟩]
  slackCount : Fin n → ℕ
  slackLabel : ∀ K, Fin (slackCount K) ↪ pairLabels
  slackWeights : ∀ K, TensorMap [P] [Vec (slackCount K)]
  kappa : TensorMap [P] [Vec n]

def FiniteLayout.leaf (l : FiniteLayout P s k) : CellLeaf.Layout P n :=
  ⟨s.mesh,l.floors,l.leafField⟩

def FiniteLayout.penalties (l : FiniteLayout P s k) : CellBoxReplay.PenaltyMaps P s.mesh :=
  fun K ι => (l.leafField K ι).penalties

def FiniteLayout.box (l : FiniteLayout P s k) : CellBoxReplay.Layout P s.mesh where
  walls := l.toLayout.walls
  constants := l.boxConstants
  rowWeight := l.boxRowWeight
  errors := l.modelErrors
  length K ι := EntryChargeData.fieldOnInput (EntryChargeData.classRow l.chargeKey ι) 3
    (l.chargeCorners K) (l.toLayout.endpoints K)

def FiniteLayout.charges (l : FiniteLayout P s k) (w : Tensor P) :
    EntryChargeData.Tables n l.chargeRows where
  keys := l.chargeKey
  corners K := project (l.chargeCorners K) w
  stretch K := project (l.chargeStretch K) w
  cap K := scalarValue (project (l.chargeCap K) w)

def FiniteLayout.pairSlack (l : FiniteLayout P s k) (w : Tensor P) :
    EntryChargeData.PairSlackTables n l.pairLabels where
  count := l.slackCount
  label := l.slackLabel
  weights K := project (l.slackWeights K) w
  kappa := project l.kappa w

def FiniteLayout.withCharges (l : FiniteLayout P s k) (w : Tensor P)
    (D : CellLayerData k C nE nM) (same : l.toLayout.mesh w = D.mesh) : CellLayerData k C nE nM :=
  { D with charges := fun
    | none => D.charges none
    | some K => (l.charges w).modeCharges (Fin.cast (congrArg CellMesh.count same).symm K) (D.mesh.box K) }

def FiniteLayout.profiles (l : FiniteLayout P s k) (w : Tensor P)
    (D : CellLayerData k C nE nM) (same : l.toLayout.mesh w = D.mesh) :
    AssemblyGamma.Profiles D l.pairDegree where
  labels := l.pairLabels
  coefficients K := project (l.pairCoefficients (Fin.cast (congrArg CellMesh.count same).symm K)) w

/-- Decode the paper fields by reading the table projections in their
native mesh order. -/
def FiniteLayout.fields (l : FiniteLayout P s k) (w : Tensor P)
    (D : CellLayerData k C nE nM) (same : l.toLayout.mesh w = D.mesh) : Fields k (l.toLayout.mesh w) :=
  let Q := l.withCharges w D same
  let S := l.pairSlack w
  let A := l.profiles w Q same
  { layouts := l.toLayout.layouts w
    leaves := CellLeaf.decode l.leaf w
    boxConstants := l.box.decode w
    high := fun _ => CellModelSplit.zeroHigh
    long := fun K => CellModelSplit.zeroLong (l.longCut K)
    entryCharges := fun K => (l.charges w).entryCharges K ((l.toLayout.mesh w).box K)
    pairLabels := l.pairLabels
    pairProfile := fun K => A.decode (Fin.cast (congrArg CellMesh.count same) K)
    portCount := l.ports
    portKey := l.portKey
    cellForm := fun K a b =>
      let coords := Equiv.cast (l.toLayout.cellIndex_eq w K)
      l.toLayout.form w K (coords a) (coords b)
    pairSlackLabels := S.labelsAt
    pairSlackWeight := S.weightAt
    kappaCost := S.kappaAt
    creditCount := l.patchCount
    creditPatch := fun j => (l.patch j).decode w
    creditOwner := l.creditOwner
    creditCoord := fun j d =>
      cast (l.toLayout.cellVar_eq w (l.creditOwner j d)).symm (l.creditCoord j d) }

/-- Use the same charge table in the cell layer and the cell entry. -/
def FiniteLayout.decode (l : FiniteLayout P s k) (w : Tensor P)
    (D : CellLayerData k C nE nM) (same : l.toLayout.mesh w = D.mesh) :
    CellCalculusEntry (l.withCharges w D same) :=
  (l.fields w D same).toPaper (l.withCharges w D same) same

end
end AlpogeBuckmaster.Translation.CellCalculusRecord
