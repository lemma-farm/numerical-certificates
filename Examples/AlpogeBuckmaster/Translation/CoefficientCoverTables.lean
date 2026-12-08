import Certificate.CoefficientCoverTables
import Translation.CoefficientEnclosureConditions
import Auxiliary.FarFieldValues
import Auxiliary.CellRows

namespace AlpogeBuckmaster.Translation.CoefficientEnclosure

open NumericalCertificates RealNode ComplexNode
open Breakdown Breakdown.CertCell Breakdown.CertCell.TailBand Breakdown.CellCert.GivenFields
open WeightEnclosure (ChartBoundLayout decodeChartBound chartBoundInput_eval)
open ModeCover (scalarArgs FarEntry CompactEntry)
open ModeCoverLabels (PieceData)
open TensorMap (pipeMaps_eval pairMaps_eval)
open private packed fourBounds coverBit from Certificate.CoefficientCoverTables
noncomputable section

private abbrev realAt (w : Tensor (CVec width)) (slot : Fin width) : ℝ :=
  (w (vecCoord slot)).re

private theorem readColumn_eval (w : Tensor (CVec width)) (slot : Fin width) :
    (ExteriorCoverData.readReal slot).eval (.cons w .nil) =
      .cons (fun _ => realAt w slot) .nil := by
  apply congrArg (fun f : Tensor R0 => (.cons f .nil : Tuple Tensor [R0]))
  funext o
  exact CellRows.endpoint_eval .here (.cons w .nil) slot o

def planeBoundValue (P : ChartParams) (b : ChartBoundLayout width)
    (w : Tensor (CVec width)) (p : ℝ × ℝ) : ℝ :=
  (decodeChartBound b w).eval P (planePoint p)

theorem packedPlaneBound_eval (length : Fin width) (b : ChartBoundLayout width)
    (w : Tensor (CVec width)) (P : ChartParams) (hL : P.L0 = realAt w length) (p : ℝ × ℝ) :
    (FarField.planeBound length b).eval (FarField.planeInput w p) =
      .cons (fun _ => planeBoundValue P b w p) .nil := by
  unfold FarField.planeBound
  rw [pipeMaps_eval, pairMaps_eval, FarField.planePointMap_eval]
  exact chartBoundInput_eval length b w (planePoint p) P hL

theorem coverColumn_eval (slot : Fin width) (w : Tensor (CVec width)) (p : ℝ × ℝ) :
    (coverColumn slot).eval (FarField.planeInput w p) =
      .cons (fun _ => realAt w slot) .nil := by
  rw [coverColumn, pipeMaps_eval]
  exact readColumn_eval w slot

def PieceLayout.decode (a : PieceLayout width e m) (w : Tensor (CVec width)) (P : ChartParams) :
    PieceData e m where
  epsFreq i := realAt w (a.epsFreq i)
  muFreq i := realAt w (a.muFreq i)
  epsInward i j := planeBoundValue P (a.epsInward i j) w
  epsOutward i j := planeBoundValue P (a.epsOutward i j) w
  muInward i j := planeBoundValue P (a.muInward i j) w
  muOutward i j := planeBoundValue P (a.muOutward i j) w

theorem PieceLayout.epsFrequencyMap_eval (a : PieceLayout width e m) (i : Fin e)
    (w : Tensor (CVec width)) (P : ChartParams) (p : ℝ × ℝ) :
    (a.epsFrequencyMap i).eval (FarField.planeInput w p) =
      .cons (fun _ => (a.decode w P).epsFreq i) .nil :=
  coverColumn_eval _ _ _

theorem PieceLayout.muFrequencyMap_eval (a : PieceLayout width e m) (i : Fin m)
    (w : Tensor (CVec width)) (P : ChartParams) (p : ℝ × ℝ) :
    (a.muFrequencyMap i).eval (FarField.planeInput w p) =
      .cons (fun _ => (a.decode w P).muFreq i) .nil :=
  coverColumn_eval _ _ _

theorem PieceLayout.epsInwardMap_eval (length : Fin width) (a : PieceLayout width e m)
    (i : Fin e) (j : Fin 4) (w : Tensor (CVec width)) (P : ChartParams)
    (hL : P.L0 = realAt w length) (p : ℝ × ℝ) :
    (a.epsInwardMap length i j).eval (FarField.planeInput w p) =
      .cons (fun _ => (a.decode w P).epsInward i j p) .nil :=
  packedPlaneBound_eval _ _ _ _ hL _

theorem PieceLayout.epsOutwardMap_eval (length : Fin width) (a : PieceLayout width e m)
    (i : Fin e) (j : Fin 4) (w : Tensor (CVec width)) (P : ChartParams)
    (hL : P.L0 = realAt w length) (p : ℝ × ℝ) :
    (a.epsOutwardMap length i j).eval (FarField.planeInput w p) =
      .cons (fun _ => (a.decode w P).epsOutward i j p) .nil :=
  packedPlaneBound_eval _ _ _ _ hL _

theorem PieceLayout.muInwardMap_eval (length : Fin width) (a : PieceLayout width e m)
    (i : Fin m) (j : Fin 4) (w : Tensor (CVec width)) (P : ChartParams)
    (hL : P.L0 = realAt w length) (p : ℝ × ℝ) :
    (a.muInwardMap length i j).eval (FarField.planeInput w p) =
      .cons (fun _ => (a.decode w P).muInward i j p) .nil :=
  packedPlaneBound_eval _ _ _ _ hL _

theorem PieceLayout.muOutwardMap_eval (length : Fin width) (a : PieceLayout width e m)
    (i : Fin m) (j : Fin 4) (w : Tensor (CVec width)) (P : ChartParams)
    (hL : P.L0 = realAt w length) (p : ℝ × ℝ) :
    (a.muOutwardMap length i j).eval (FarField.planeInput w p) =
      .cons (fun _ => (a.decode w P).muOutward i j p) .nil :=
  packedPlaneBound_eval _ _ _ _ hL _

theorem PieceLayout.epsMap_eval (length : Fin width) (a : PieceLayout width e m) (i : Fin e)
    (w : Tensor (CVec width)) (P : ChartParams) (hL : P.L0 = realAt w length) (p : ℝ × ℝ) :
    let d := a.decode w P
    (a.epsMap length i).eval (FarField.planeInput w p) =
      scalarArgs [d.epsFreq i, d.epsInward i 0 p, d.epsInward i 1 p, d.epsInward i 2 p,
        d.epsInward i 3 p, d.epsOutward i 0 p, d.epsOutward i 1 p, d.epsOutward i 2 p,
        d.epsOutward i 3 p] := by
  intro d
  simp only [PieceLayout.epsMap, fourBounds, pairMaps_eval, packedPlaneBound_eval _ _ _ _ hL,
    PieceLayout.epsFrequencyMap_eval a i w P]
  rfl

theorem PieceLayout.muMap_eval (length : Fin width) (a : PieceLayout width e m) (i : Fin m)
    (w : Tensor (CVec width)) (P : ChartParams) (hL : P.L0 = realAt w length) (p : ℝ × ℝ) :
    let d := a.decode w P
    (a.muMap length i).eval (FarField.planeInput w p) =
      scalarArgs [d.muFreq i, d.muInward i 0 p, d.muOutward i 0 p, d.muOutward i 1 p] := by
  intro d
  simp only [PieceLayout.muMap, pairMaps_eval, packedPlaneBound_eval _ _ _ _ hL,
    PieceLayout.muFrequencyMap_eval a i w P]
  rfl

private theorem coverBit_eval (member : Bool) (w : Tensor (CVec width)) (p : ℝ × ℝ) :
    (coverBit width member).eval (FarField.planeInput w p) =
      .cons (fun _ => bit member) .nil := by
  cases member <;> rfl

theorem PieceLayout.epsSetMap_eval (length : Fin width) (a : PieceLayout width e m)
    (s : ModeCoverLabels.Layout e m) (b : s.Bucket) (i : Fin e) (cls : C)
    (w : Tensor (CVec width)) (P : ChartParams) (hL : P.L0 = realAt w length) (p : ℝ × ℝ) :
    let d := s.pieceBounds b cls (a.decode w P)
    (a.epsSetMap length s b i).eval (FarField.planeInput w p) =
      scalarArgs [bit (d.epsMember i), d.epsFreqLow i, d.epsInward i 0 p, d.epsInward i 1 p,
        d.epsInward i 2 p, d.epsInward i 3 p, d.epsOutward i 0 p, d.epsOutward i 1 p,
        d.epsOutward i 2 p, d.epsOutward i 3 p] := by
  cases b with
  | inl ι =>
    simp only [PieceLayout.epsSetMap, pairMaps_eval, coverBit_eval, a.epsMap_eval _ _ _ _ hL]
    rfl
  | inr axial => rfl

theorem PieceLayout.muSetMap_eval (length : Fin width) (a : PieceLayout width e m)
    (s : ModeCoverLabels.Layout e m) (b : s.Bucket) (i : Fin m) (cls : C)
    (w : Tensor (CVec width)) (P : ChartParams) (hL : P.L0 = realAt w length) (p : ℝ × ℝ) :
    let d := s.pieceBounds b cls (a.decode w P)
    (a.muSetMap length s b i).eval (FarField.planeInput w p) =
      scalarArgs [bit (d.muMember i), d.muFreqLow i, d.muInward i 0 p, 0,
        d.muOutward i 0 p, d.muOutward i 1 p] := by
  cases b with
  | inl ι =>
    simp only [PieceLayout.muSetMap, pipeMaps_eval, pairMaps_eval, coverBit_eval, a.muMap_eval _ _ _ _ hL]
    rfl
  | inr axial => rfl

def FarLayout.decode (a : FarLayout width e m) (w : Tensor (CVec width)) (P : ChartParams) :
    FarEntry e m where
  shape := a.shape
  radius := realAt w a.radius
  pieces := a.pieces.decode w P
  inverseSquare := realAt w a.inverseSquare
  gradient := realAt w a.gradient
  velocity := realAt w a.velocity
  cross := realAt w a.cross

def CompactLayout.decode (a : CompactLayout width e m) (w : Tensor (CVec width))
    (P : ChartParams) : CompactEntry e m :=
  ⟨a.pieces.decode w P, planeBoundValue P a.shift w⟩

theorem CompactLayout.shiftMap_eval (length : Fin width) (a : CompactLayout width e m)
    (w : Tensor (CVec width)) (P : ChartParams) (hL : P.L0 = realAt w length) (p : ℝ × ℝ) :
    (a.shiftMap length).eval (FarField.planeInput w p) =
      .cons (fun _ => (a.decode w P).shift p) .nil :=
  packedPlaneBound_eval _ _ _ _ hL _

def coefficientArgs (c : ModeCoefficients) : Tuple Tensor CoverCoefficients :=
  scalarArgs [c.hess,c.curlHess,c.curl,c.strain,c.velocity]

def ResolvedColumns.decode (a : ResolvedColumns width) (w : Tensor (CVec width)) :
    ModeCoefficients :=
  ⟨realAt w a.hess,realAt w a.curlHess,realAt w a.curl,realAt w a.strain,realAt w a.velocity⟩

theorem ResolvedColumns.read_eval (a : ResolvedColumns width) (w : Tensor (CVec width)) :
    a.read.eval (.cons w .nil) = coefficientArgs (a.decode w) := by
  simp only [ResolvedColumns.read, pairMaps_eval, readColumn_eval]
  rfl

def CoverTableLayout.resolvedAt (a : CoverTableLayout width n s) (w : Tensor (CVec width))
    (K : Fin n) (ι : ModeCoverLabels.Label) : ModeCoefficients :=
  match (a.resolved K).find? (fun row => row.1 == ι) with
  | some row => row.2.decode w
  | none => ⟨0,0,0,0,0⟩

theorem CoverTableLayout.resolvedMap_eval (a : CoverTableLayout width n s)
    (w : Tensor (CVec width)) (K : Fin n) (ι : ModeCoverLabels.Label) :
    (a.resolvedMap K ι).eval (.cons w .nil) = coefficientArgs (a.resolvedAt w K ι) := by
  unfold CoverTableLayout.resolvedMap CoverTableLayout.resolvedAt
  cases h : (a.resolved K).find? (fun row => row.1 == ι) with
  | none => rfl
  | some row => exact row.2.read_eval w

/-- Decode the numerical entries while retaining the paper cell mesh and cover ownership. -/
def CoverTableLayout.decode {D : CellLayerData k C e m} {s : ModeCoverLabels.Layout e m}
    (a : CoverTableLayout width D.mesh.count s) (w : Tensor (CVec width)) (P : ChartParams) :
    CoverData D s where
  cell K b := (a.cell K b).decode w P
  far b := (a.far b).decode w P
  compact b := (a.compact b).decode w P
  floor := realAt w a.floor
  resolvedLow K ι := a.resolvedAt w K ι
  resolvedFloor := realAt w a.resolvedFloor

def CoverTableLayout.piecesAt {D : CellLayerData k C e m} {s : ModeCoverLabels.Layout e m}
    (a : CoverTableLayout width D.mesh.count s) (i : CoverIndex D s) :
    PieceLayout width e m :=
  match i with
  | .inl i => a.cell i.val.1 i.val.2
  | .inr (.inl b) => (a.far b).pieces
  | .inr (.inr b) => (a.compact b).pieces

theorem CoverTableLayout.piecesAt_decode {D : CellLayerData k C e m} {s : ModeCoverLabels.Layout e m}
    (a : CoverTableLayout width D.mesh.count s) (w : Tensor (CVec width)) (P : ChartParams)
    (i : CoverIndex D s) :
    (a.piecesAt i).decode w P = (a.decode (D := D) w P).pieces i := by
  rcases i with i | b | b <;> rfl

theorem CoverTableLayout.floorMap_eval {D : CellLayerData k C e m} {s : ModeCoverLabels.Layout e m}
    (a : CoverTableLayout width D.mesh.count s) (w : Tensor (CVec width)) (P : ChartParams) :
    a.floorMap.eval (.cons w .nil) = .cons (fun _ => (a.decode (D := D) w P).floor) .nil :=
  readColumn_eval _ _

theorem CoverTableLayout.resolvedFloorMap_eval {D : CellLayerData k C e m}
    {s : ModeCoverLabels.Layout e m} (a : CoverTableLayout width D.mesh.count s)
    (w : Tensor (CVec width)) (P : ChartParams) :
    a.resolvedFloorMap.eval (.cons w .nil) =
      .cons (fun _ => (a.decode (D := D) w P).resolvedFloor) .nil :=
  readColumn_eval _ _

end
end AlpogeBuckmaster.Translation.CoefficientEnclosure
