import Auxiliary.ModeCoverGeometry

namespace AlpogeBuckmaster.Translation.ModeCover

open Breakdown.CertCell NumericalCertificates
open private packedArgs pull from Certificate.ModeCoverGeometry

noncomputable section

namespace Shape

private def scalarCoord : Coord [] := fun i => Fin.elim0 i

/-- The radius is read from the same parent witness as the cell endpoints. -/
def readRadius (radius : TensorMap [P] [R0]) (w : Tensor P) : ℝ :=
  (radius.eval (.cons w .nil)).get .here scalarCoord

private theorem singletonTuple (t : Tuple Tensor [Q]) : t = .cons (t.get .here) .nil := by
  cases t with | cons x xs => cases xs; rfl

private theorem packedArgs_eval (walls : TensorMap [P] [CellMesh.Data n])
    (radius : TensorMap [P] [R0]) (w : Tensor P) (ε : ℝ) :
    (packedArgs walls radius).eval (.cons w (.cons (fun _ => ε) .nil)) =
      .cons ((walls.eval (.cons w .nil)).get .here)
        (.cons (fun _ => readRadius radius w) (.cons (fun _ => ε) .nil)) := by
  simp only [packedArgs, TensorMap.pairMaps_eval, TensorMap.pipeMaps_eval]
  change ((walls.eval (.cons w .nil)).append (radius.eval (.cons w .nil))).append
        (.cons (a := R0) (fun _ => ε) .nil) = _
  conv_lhs =>
    rw [singletonTuple (walls.eval _), singletonTuple (radius.eval _)]
  have hr : (radius.eval (.cons w .nil)).get .here = fun _ => readRadius radius w := by
    funext u
    exact congrArg ((radius.eval (.cons w .nil)).get .here) (funext fun j => Fin.elim0 j)
  rw [hr]
  rfl

private theorem pull_mem (walls : TensorMap [P] [CellMesh.Data n])
    (radius : TensorMap [P] [R0]) (g : Region (CellMesh.Data n) [R0,R0])
    (w : Tensor P) (ε : ℝ) :
    (pull (packedArgs walls radius) g).Mem w (.cons (fun _ => ε) .nil) ↔
      g.Mem ((walls.eval (.cons w .nil)).get .here)
        (.cons (fun _ => readRadius radius w) (.cons (fun _ => ε) .nil)) := by
  unfold pull Region.Mem
  rw [TensorMap.pipeMaps_eval, packedArgs_eval]

private theorem all_checks (s : Shape) (walls : TensorMap [P] [CellMesh.Data n])
    (radius : TensorMap [P] [R0]) (w : (s.geometryCertificate walls radius).witness)
    (ε : ℝ) (hε : 0 < ε) :
    let xs := Tuple.cons (F := Tensor) (a := R0) (fun _ => readRadius radius w.val)
      (.cons (fun _ => ε) .nil)
    let data := (walls.eval (.cons w.val .nil)).get .here
    (radiusCheck (n := n)).Mem data xs ∧ ∀ i, (s.cellCheck i).Mem data xs := by
  let args := packedArgs walls radius
  let ts : Tuple Tensor [R0] := .cons (fun _ => ε) .nil
  have test := w.property ts (show (s.geometryCertificate walls radius).premise.Mem w.val ts from
    ⟨fun _ => hε, trivial⟩)
  have fold_mem (cells : List (Fin n))
      (h : (cells.foldr (fun i rest => (pull args (s.cellCheck i)).inter rest)
        (pull args radiusCheck)).Mem w.val ts) :
      (pull args radiusCheck).Mem w.val ts ∧ ∀ i ∈ cells, (pull args (s.cellCheck i)).Mem w.val ts := by
    induction cells with
    | nil => exact ⟨h, by simp⟩
    | cons i cells ih =>
      obtain ⟨hi, ht⟩ := (Region.inter_mem _ _ _ _).mp h
      obtain ⟨hr, hc⟩ := ih ht
      exact ⟨hr, fun j hj => (List.mem_cons.mp hj).elim (· ▸ hi) (hc j)⟩
  obtain ⟨hr, hc⟩ := fold_mem (List.finRange n) test
  exact ⟨(pull_mem walls radius _ _ _).mp hr,
    fun i => (pull_mem walls radius _ _ _).mp (hc i (List.mem_finRange i))⟩

private def upperEnd (walls : Tensor (CellMesh.Data n)) (R ε : ℝ) (i : Fin n) (j : Fin 4) :
    Tensor R0 :=
  (CellRows.endpoint (.here : Slot [CellMesh.Data n,R0,R0] _) (CellMesh.wall i j)).eval
    (.cons walls (.cons (fun _ => R) (.cons (fun _ => ε) .nil)))

private theorem upperEnd_eval (walls : Tensor (CellMesh.Data n)) (R ε : ℝ) (i : Fin n)
    (j : Fin 4) (u : Coord []) :
    upperEnd walls R ε i j u = CellMesh.readWall walls (CellMesh.wall i j) :=
  CellRows.endpoint_eval _ _ _ _

private theorem ray_check (data : Tensor (CellMesh.Data n)) (R ε : ℝ) (i : Fin n)
    (test : (cellCheck .ray i).Mem data (.cons (fun _ => R) (.cons (fun _ => ε) .nil))) :
    0 < R ^ 2 - ((CellMesh.decodeBox data i).r₂ ^ 2 + (CellMesh.decodeBox data i).z₂ ^ 2) + ε := by
  have pos := test.1 scalarCoord
  change 0 < ∑ _ : Coord [], ∑ a : Coord [], ∑ b : Coord [], ∑ _ : Coord [],
    (R ^ 2 - (upperEnd data R ε i 1 a ^ 2 + upperEnd data R ε i 3 b ^ 2) + ε) at pos
  simpa [CellMesh.decodeBox, upperEnd_eval, Coord] using pos

private theorem square_check (data : Tensor (CellMesh.Data n)) (R ε : ℝ) (i : Fin n)
    (test : (cellCheck .square i).Mem data (.cons (fun _ => R) (.cons (fun _ => ε) .nil))) :
    0 < R - (CellMesh.decodeBox data i).r₂ + ε ∧ 0 < R - (CellMesh.decodeBox data i).z₂ + ε := by
  have radial := test.1 scalarCoord
  have height := test.2.1 scalarCoord
  change 0 < ∑ _ : Coord [], ∑ a : Coord [], ∑ _ : Coord [],
    (R - upperEnd data R ε i 1 a + ε) at radial
  change 0 < ∑ _ : Coord [], ∑ a : Coord [], ∑ _ : Coord [],
    (R - upperEnd data R ε i 3 a + ε) at height
  simpa [CellMesh.decodeBox, upperEnd_eval, Coord] using And.intro radial height

private theorem fits_of_checks (s : Shape) (layout : CellMesh.Layout n)
    (data : Tensor (CellMesh.Data n)) (R : ℝ)
    (h : ∀ ε : ℝ, 0 < ε → ∀ i,
      (s.cellCheck i).Mem data (.cons (fun _ => R) (.cons (fun _ => ε) .nil))) :
    s.MeshFits R (CellMesh.decodeMesh layout data) := by
  intro i
  cases s with
  | ray =>
    apply sub_nonneg.mp
    exact (nonnegative_iff_positive_slack _).2 fun ε hε => ray_check _ _ _ _ (h ε hε i)
  | square =>
    exact ⟨sub_nonneg.mp ((nonnegative_iff_positive_slack _).2 fun ε hε =>
        (square_check _ _ _ _ (h ε hε i)).1),
      sub_nonneg.mp ((nonnegative_iff_positive_slack _).2 fun ε hε =>
        (square_check _ _ _ _ (h ε hε i)).2)⟩

/-- A passing geometry witness establishes the actual decoded mesh's
containment and strict positivity of the same decoded cutoff. -/
theorem geometry_of_witness (s : Shape) (layout : CellMesh.Layout n)
    (walls : TensorMap [P] [CellMesh.Data n]) (radius : TensorMap [P] [R0])
    (w : (s.geometryCertificate walls radius).witness) :
    let R := readRadius radius w.val
    let M := CellMesh.decodeMesh layout ((walls.eval (.cons w.val .nil)).get .here)
    0 < R ∧ s.MeshFits R M :=
  ⟨(all_checks s walls radius w 1 zero_lt_one).1.1 scalarCoord,
    fits_of_checks s layout _ _ fun ε hε => (all_checks s walls radius w ε hε).2⟩

end Shape
end
end AlpogeBuckmaster.Translation.ModeCover
