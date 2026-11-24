import Translation.TreeGaugeFaceRow
import Translation.TreeGaugeStack
import Translation.TreeCandidateGaugeProgram
import Translation.TreeCandidateIntVector

namespace AlpogeBuckmaster.Translation.TreeGaugePhysical
open NumericalCertificates RealNode Breakdown.CertCell
open Breakdown.CellCert.CellAnalysis Breakdown.CellCert.CellCoordinates
open TreeCandidate TreeCandidate.Program
open CellReductionCredit (faceBounds faceBounds_eval wallTuple faceTuple)
open private reads from Translation.TreeCandidateGaugeProgram
noncomputable section

/-- A key reads its radial coordinate from a side or a corner of the
native cell. Private keys impose no geometric condition. -/
inductive GeometrySource (P : TensorTy) where
  | private_
  | side (walls : TensorMap [P] Walls) (tag : Fin 4)
  | point (walls : TensorMap [P] Walls) (outer strict : Bool)

def GeometrySource.strict : GeometrySource P → Bool
  | .private_ => false
  | .side _ tag => decide (tag.val < 2)
  | .point _ _ strict => strict

def GeometrySource.wallAgreement (g : GeometrySource P) (w : Tensor P) (B : CellBox) : Prop :=
  match g with
  | .private_ => True
  | .side walls _ | .point walls _ _ => walls.eval (.cons w .nil) = wallTuple B

def GeometrySource.geometry (g : GeometrySource P) (B : CellBox) : Bool × ℝ :=
  match g with
  | .private_ => (false,0)
  | .side _ tag =>
      let f := CellCalculusLayout.face B CellCalculusLayout.intervalCoef tag
      if f.radial then (true,f.level) else (false,f.lo)
  | .point _ outer strict => (strict,if outer then B.r₂ else B.r₁)

def GeometrySource.coordinate (g : GeometrySource P) : Values P R0 :=
  match g with
  | .private_ => tensorMap [_w] =>
      letTensor out : R0 := ∑ᵀ over [] => 0;
      yieldTensors [out]
  | .side walls tag => (walls.pipeMaps (faceBounds tag)).pipeMaps
      (.ret (.cons (if tag.val < 2 then .here else .next (.next .here)) .nil))
  | .point walls outer _ =>
      walls.pipeMaps (.ret (.cons (if outer then .next .here else .here) .nil))

theorem GeometrySource.strict_eq (g : GeometrySource P) (B : CellBox) :
    g.strict = (g.geometry B).1 := by
  cases g with
  | private_ => rfl
  | point => rfl
  | side walls tag =>
    by_cases h : tag.val < 2 <;> simp [GeometrySource.strict, GeometrySource.geometry, CellCalculusLayout.face,h]

theorem GeometrySource.coordinate_at (g : GeometrySource P) (w : Tensor P) (B : CellBox)
    (same : g.wallAgreement w B) (o : Coord []) :
    Program.read g.coordinate w o = (g.geometry B).2 := by
  cases g with
  | private_ => rfl
  | side walls tag =>
    have E : walls.eval (.cons w .nil) = wallTuple B := same
    unfold Program.read GeometrySource.coordinate GeometrySource.geometry
    rw [TensorMap.pipeMaps_eval, TensorMap.pipeMaps_eval, E, faceBounds_eval CellCalculusLayout.intervalCoef]
    by_cases h : tag.val < 2 <;> simp [h, faceTuple, CellCalculusLayout.face, TensorMap.eval,
      Tuple.get, selectTensors]
  | point walls outer strict =>
    have E : walls.eval (.cons w .nil) = wallTuple B := same
    unfold Program.read GeometrySource.coordinate GeometrySource.geometry
    rw [TensorMap.pipeMaps_eval, E]
    cases outer <;> rfl

variable {D : CellLayerData k C e m} {R : CellCalculus.CellCalculusEntry D}
  {s : TreeCandidate.Layout R} {c : Packed.Codes s} {P : TensorTy}

/-- Test the half-plane predicate on coordinates projected from the native
wall table, with the discrete strictness flags of the same keys. -/
def withKeyGeometry (l : TreeCandidateGaugeProgram.Layout P s c)
    (source : Fin l.skeletonRows → GeometrySource P) : TreeCandidateGaugeProgram.Layout P s c :=
  { l with
    geometryStrict := l.tree.pipeMaps (Packed.intVector (fun i => if (source i).strict then 1 else 0))
    geometryCoordinate := stackScalars (fun i => (source i).coordinate) }

theorem geometry_views (l : TreeCandidateGaugeProgram.Layout P s c)
    (source : Fin l.skeletonRows → GeometrySource P) (w : Tensor P)
    (box : Fin l.skeletonRows → CellBox) (wall : ∀ i, (source i).wallAgreement w (box i))
    (key : ∀ i, (source i).geometry (box i) = TreeGauge.geometryData
      (TreeGauge.rowKey R (l.skeletonRow.symm i))) (ε : ℝ) :
    let l' := withKeyGeometry l source
    (reads w (.cons l'.geometryStrict (.cons l'.geometryCoordinate .nil))).append
      (.cons (fun _ => ε) .nil) = TreeGauge.geometryTests (TreeGauge.rowKey R ∘ l'.skeletonRow.symm) ε := by
  intro l'
  let flag i := (if (source i).strict then 1 else 0 : ℤ)
  have flagEq : Program.read l'.geometryStrict w = fun u : Coord [l.skeletonRows] =>
      if (TreeGauge.geometryData (TreeGauge.rowKey R (l.skeletonRow.symm (u 0)))).1 then 1 else 0 := by
    change Program.read (l.tree.pipeMaps (Packed.intVector flag)) w = _
    rw [read_pipeMaps]
    change ((Packed.intVector flag).eval (.cons (Program.read l.tree w) .nil)).get .here = _
    rw [Packed.intVector_read]
    funext u
    let i : Fin l.skeletonRows := u 0
    have strict := ((source i).strict_eq (box i)).trans (congrArg Prod.fst (key i))
    exact congrArg (fun b : Bool => if b then (1 : ℤ) else 0) strict
  have coordEq : Program.read l'.geometryCoordinate w = fun u : Coord [l.skeletonRows] =>
      (TreeGauge.geometryData (TreeGauge.rowKey R (l.skeletonRow.symm (u 0)))).2 := by
    funext u
    have ho : vecCoord (u 0) = u := by
      funext j
      exact Fin.cases rfl (fun j => j.elim0) j
    let i : Fin l.skeletonRows := u 0
    calc
      Program.read l'.geometryCoordinate w u = Program.read l'.geometryCoordinate w (vecCoord i) :=
        congrArg _ ho.symm
      _ = _ := by
        change Program.read (stackScalars (fun i => (source i).coordinate)) w (vecCoord i) = _
        rw [stackScalars_read, (source i).coordinate_at w (box i) (wall i), key]
  change Tuple.cons (a := Flags l.skeletonRows) (Program.read l'.geometryStrict w)
    (.cons (Program.read l'.geometryCoordinate w) (.cons (fun _ => ε) .nil)) =
    TreeGauge.geometryTests (TreeGauge.rowKey R ∘ l.skeletonRow.symm) ε
  erw [flagEq, coordEq]
  rfl

end
end AlpogeBuckmaster.Translation.TreeGaugePhysical
