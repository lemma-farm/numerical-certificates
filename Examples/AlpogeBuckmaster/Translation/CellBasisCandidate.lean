import Certificate.CellBasisCandidate
import Auxiliary.CellBasisChecks
import Translation.EnergyLeafBasis
import Translation.CellMesh

namespace AlpogeBuckmaster.Translation.CellBasisCandidate
open NumericalCertificates RealNode EnergyLeaf
open private member_of_fold from Auxiliary.CellMesh
noncomputable section

variable {P : TensorTy} {n : ℕ}

private def project (f : TensorMap [P] [Q]) (w : Tensor P) : Tensor Q :=
  (f.eval (.cons w .nil)).get .here

def meshData (l : Layout P n) (w : Tensor P) : Tensor (CellMesh.Data n) :=
  project l.walls w

def tables (l : Layout P n) (w : Tensor P) (K : Fin n) : BasisTables (l.degree K + 1) where
  radial := project (l.radial K) w
  height := project (l.height K) w

private theorem cons_get (t : Tuple Tensor [Q]) : t = .cons (t.get .here) .nil := by
  cases t with
  | cons c rest => cases rest; rfl

private theorem endpoints_eval (w : Tensor (CellMesh.Data n)) (K : Fin n) (radial : Bool) :
    (endpoints K radial).eval (.cons w .nil) =
      .cons (fun _ => CellMesh.readWall w (CellMesh.wall K (lower radial)))
        (.cons (fun _ => CellMesh.readWall w (CellMesh.wall K (upper radial))) .nil) := by
  let lo := (CellRows.endpoint (.here : Slot [CellMesh.Data n] _) (CellMesh.wall K (lower radial))).eval
    (.cons w .nil)
  let env := Tuple.cons (a := R0) lo (.cons w .nil)
  let hi := (CellRows.endpoint (.next .here) (CellMesh.wall K (upper radial))).eval env
  have hlo : lo = fun _ => CellMesh.readWall w (CellMesh.wall K (lower radial)) := by
    funext o
    exact CellRows.endpoint_eval .here (.cons w .nil) _ o
  have hhi : hi = fun _ => CellMesh.readWall w (CellMesh.wall K (upper radial)) := by
    funext o
    exact CellRows.endpoint_eval (.next .here) env _ o
  change Tuple.cons (F := Tensor) (a := R0) lo (Tuple.cons (a := R0) hi .nil) = _
  rw [hlo, hhi]

private def test (ε : ℝ) : Tuple Tensor [R0] := .cons (fun _ => ε) .nil

private theorem axisArgs_eval (l : Layout P n) (w : Tensor P) (K : Fin n) (radial : Bool) (ε : ℝ) :
    (axisArgs l K radial).eval (.cons w (test ε)) =
      .cons (project (axisTable l K radial) w)
        (CellBasis.samples (CellMesh.readWall (meshData l w) (CellMesh.wall K (lower radial)))
          (CellMesh.readWall (meshData l w) (CellMesh.wall K (upper radial))) ε) := by
  unfold axisArgs
  simp only [TensorMap.pairMaps_eval, TensorMap.pipeMaps_eval]
  change (((axisTable l K radial).eval (.cons w .nil)).append
    ((endpoints K radial).eval (l.walls.eval (.cons w .nil)))).append (test ε) = _
  conv_lhs =>
    rw [cons_get ((axisTable l K radial).eval (.cons w .nil))]
    rw [cons_get (l.walls.eval (.cons w .nil))]
  rw [endpoints_eval]
  rfl

private theorem axis_checked (l : Layout P n) (w : Tensor P)
    (pass : ∀ xs, (certificate l).premise.Mem w xs → (certificate l).conclusion.Mem w xs)
    (K : Fin n) (radial : Bool) :
    CellBasis.Checked (project (axisTable l K radial) w) (shift l K radial)
      (CellMesh.readWall (meshData l w) (CellMesh.wall K (lower radial)))
      (CellMesh.readWall (meshData l w) (CellMesh.wall K (upper radial))) := by
  constructor
  intro r hr ε he
  have hx : (certificate l).premise.Mem w (test ε) := ⟨fun _ => he, trivial⟩
  have mem : liftCheck l K radial r ∈ checks l := by
    apply List.mem_flatMap.mpr
    refine ⟨K, List.mem_finRange K, ?_⟩
    have selected : liftCheck l K radial r ∈ axisChecks l K radial :=
      List.mem_map_of_mem hr
    cases radial
    · exact List.mem_append_right _ selected
    · exact List.mem_append_left _ selected
  have passed := member_of_fold (checks l) _ w (test ε) (pass _ hx) _ mem
  simpa only [Region.Mem, liftCheck, TensorMap.pipeMaps_eval, axisArgs_eval] using passed

private theorem radial_shift (l : Layout P n) (w : Tensor P) (K : Fin n)
    (mesh : (CellMesh.certificate l.mesh).witness) (same : mesh.val = meshData l w) :
    shift l K true = if (CellMesh.decodeBox (meshData l w) K).r₁ = 0 then 1 else 0 := by
  rw [← same]
  change shift l K true = if CellMesh.readWall mesh.val (CellMesh.wall K 0) = 0 then 1 else 0
  have axis := (CellMesh.cell_of_witness l.mesh mesh K).2.1
  cases e : (l.mesh.cells K).axis
  · have rad : 0 < CellMesh.readWall mesh.val (CellMesh.wall K 0) := by simpa [e] using axis
    simp [shift, e, rad.ne']
  · have rad : CellMesh.readWall mesh.val (CellMesh.wall K 0) = 0 := by simpa [e] using axis
    simp [shift, e, rad]

/-- The packed residuals supply the radial and height checks at the box
decoded from the same mesh used for the row certificate. -/
theorem checked_of_pass (l : Layout P n) (w : Tensor P)
    (pass : ∀ xs, (certificate l).premise.Mem w xs → (certificate l).conclusion.Mem w xs)
    (mesh : (CellMesh.certificate l.mesh).witness) (same : mesh.val = meshData l w) (K : Fin n) :
    let b := tables l w K
    let box := CellMesh.decodeBox (meshData l w) K
    CellBasis.Checked b.radial (if box.r₁ = 0 then 1 else 0) box.r₁ box.r₂ ∧
      CellBasis.Checked b.height 0 box.z₁ box.z₂ := by
  intro b box
  constructor
  · rw [← radial_shift l w K mesh same]
    exact axis_checked l w pass K true
  · exact axis_checked l w pass K false

theorem checked (l : Layout P n) (w : (certificate l).witness)
    (mesh : (CellMesh.certificate l.mesh).witness) (same : mesh.val = meshData l w.val) (K : Fin n) :
    let b := tables l w.val K
    let box := CellMesh.decodeBox (meshData l w.val) K
    CellBasis.Checked b.radial (if box.r₁ = 0 then 1 else 0) box.r₁ box.r₂ ∧
      CellBasis.Checked b.height 0 box.z₁ box.z₂ :=
  checked_of_pass l w.val w.property mesh same K

end
end AlpogeBuckmaster.Translation.CellBasisCandidate
