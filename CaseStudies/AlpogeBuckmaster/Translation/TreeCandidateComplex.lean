import Certificate.TreeCandidateComplex
import Translation.ComplexEnclosure
import Translation.TreeCandidateProgramTools

namespace AlpogeBuckmaster.Translation.ComplexNode
open NumericalCertificates RealNode
open Breakdown.CertCell.Certificate (SignedTree)
open TensorMap (pipeMaps_eval pairMaps_eval)
open private coordinatesMap indexRegion rowsRegion errorsRegion formsRegion pivotsRegion columnsRegion
  from Certificate.TreeCandidateComplex
noncomputable section

namespace ComplexPrograms
open TreeCandidate.Program

attribute [local irreducible] rows errorChecks forms pivotTransport columnPlacement realColumns

variable (p : ComplexPrograms P n pos neg width cols)

private def origin : Coord [] := fun i => Fin.elim0 i

private theorem factor_eta (x : Tensor R0) : x = fun _ => x origin := by
  funext o
  rw [show o = origin from funext fun i => Fin.elim0 i]

def decode (w : Tensor P) : EnclosureTables n pos neg width where
  row :=
    { input := TreeCandidate.Program.read p.input w
      base := TreeCandidate.Program.read p.base w
      pivots := TreeCandidate.Program.read p.pivots w
      pivotValue := TreeCandidate.Program.read p.pivotValue w
      plusCols := TreeCandidate.Program.read p.plusCols w
      minusCols := TreeCandidate.Program.read p.minusCols w
      E := TreeCandidate.Program.read p.E w
      F := TreeCandidate.Program.read p.F w
      weight := TreeCandidate.Program.read p.weight w
      radius := TreeCandidate.Program.read p.radius w }
  realIndex := TreeCandidate.Program.read p.realIndex w
  imagIndex := TreeCandidate.Program.read p.imagIndex w
  imagSign := TreeCandidate.Program.read p.imagSign w
  factor := TreeCandidate.Program.read p.factor w origin
  assembled := TreeCandidate.Program.read p.assembled w
  front := TreeCandidate.Program.read p.front w
  treePivot := TreeCandidate.Program.read p.treePivot w
  treeSlack := TreeCandidate.Program.read p.treeSlack w

private theorem collect_nil_eval (w : Tensor P) :
    (collect (.nil : Tuple (Values P) [])).eval (.cons w .nil) = .nil := rfl

private theorem coordinatesMap_read (w : Tensor P) :
    TreeCandidate.Program.read (coordinatesMap p) w = (p.decode w).coordinates := by
  simp only [TreeCandidate.Program.read, coordinatesMap, pipeMaps_eval, collect_cons_eval, collect_nil_eval,
    EnclosureTables.coordinates, decode]

private theorem vector_eval (w : Tensor P) (x : Fin width → ℝ) (ε : ℝ) :
    vector.eval (.cons w (tests x ε)) = .cons (fun o => x (o 0)) .nil := rfl

private theorem slack_eval (w : Tensor P) (x : Fin width → ℝ) (ε : ℝ) :
    slack.eval (.cons w (tests x ε)) = .cons (fun _ => ε) .nil := rfl

private theorem indexRegion_mem (f : TensorMap [P] [Flags n]) (w : Tensor P)
    (q : Tuple Tensor (Tests width)) :
    (indexRegion f).Mem w q ↔ allPositive [[n],[n]] ((optionalIndices n width).eval (.cons (TreeCandidate.Program.read f w) .nil)) := by
  simp only [indexRegion, kernel_mem, static_eval, readTuple]

private theorem rowsRegion_mem (w : Tensor P) (x : Fin width → ℝ) (ε : ℝ) :
    (rowsRegion p).Mem w (tests x ε) ↔ allPositive [[n],[n,n],[n,n],[n]] ((p.decode w).row.eval ε) := by
  simp only [rowsRegion, kernel_mem, pairMaps_eval, static_eval, collect_cons_eval, collect_nil_eval,
    slack_eval, Tuple.append, RowsTables.eval, RowsTables.args, decode]

private theorem errorsRegion_mem (w : Tensor P) (x : Fin width → ℝ) (ε : ℝ) :
    (errorsRegion p).Mem w (tests x ε) ↔
      allPositive [[n,n],[n,n],[n,n],[n,n]]
        ((errorChecks n).eval (errorArgs (p.decode w).row.E (p.decode w).row.F ε)) := by
  simp only [errorsRegion, kernel_mem, pairMaps_eval, static_eval, readTuple, slack_eval, Tuple.append,
    errorArgs, decode]

private theorem formsRegion_mem (w : Tensor P) (x : Fin width → ℝ) (ε : ℝ) :
    (formsRegion p).Mem w (tests x ε) ↔ allPositive [[],[],[]] ((p.decode w).forms.eval x ε) := by
  simp only [formsRegion, kernel_mem, pairMaps_eval, static_eval, collect_cons_eval, collect_nil_eval,
    coordinatesMap_read, slack_eval, vector_eval, Tuple.append, ComplexFormTables.eval, ComplexFormTables.args,
    EnclosureTables.forms, decode]
  rw [factor_eta (TreeCandidate.Program.read p.factor w)]

private theorem pivotsRegion_mem (w : Tensor P) (x : Fin width → ℝ) (ε : ℝ) :
    (pivotsRegion p).Mem w (tests x ε) ↔
      let d := p.decode w
      allPositive [[n],[n],[width],[width]] ((pivotTransport n width).eval
        (pivotArgs d.realIndex d.imagIndex d.imagSign d.row.pivots d.row.pivotValue d.row.radius
          d.treePivot d.treeSlack d.factor ε)) := by
  simp only [pivotsRegion, kernel_mem, pairMaps_eval, static_eval, collect_cons_eval, collect_nil_eval,
    slack_eval, Tuple.append, pivotArgs, decode]
  rw [factor_eta (TreeCandidate.Program.read p.factor w)]

private def placement (w : Tensor P) : ColumnPlacementTables width neg cols :=
  let d := p.decode w
  let projected := (realColumns n width neg).eval (realColumnArgs d.coordinates d.row.minusCols d.factor)
  { placeRe := TreeCandidate.Program.read p.placeRe w
    placeIm := TreeCandidate.Program.read p.placeIm w
    owner := TreeCandidate.Program.read p.columnOwner w
    columns := TreeCandidate.Program.read p.columns w
    expectedRe := projected.get .here
    expectedIm := projected.get (.next .here) }

private theorem two_eval (u : Tuple Tensor [A,B]) :
    u = .cons (u.get .here) (.cons (u.get (.next .here)) .nil) := by
  cases u with | cons a u =>
  cases u with | cons b u =>
  cases u
  rfl

private theorem columnsRegion_mem (w : Tensor P) (x : Fin width → ℝ) (ε : ℝ) (nodeId : ℕ) :
    (columnsRegion p nodeId).Mem w (tests x ε) ↔
      allPositive [[cols],[neg],[neg],[width,neg],[width,neg]]
        ((columnPlacement width neg cols nodeId).eval ((p.placement w).args ε)) := by
  simp only [columnsRegion, kernel_mem, pairMaps_eval, static_eval, pipeMaps_eval, collect_cons_eval,
    collect_nil_eval, coordinatesMap_read, slack_eval, ColumnPlacementTables.args, placement,
    realColumnArgs, decode, Tuple.append]
  rw [factor_eta (TreeCandidate.Program.read p.factor w)]
  generalize (realColumns n width neg).eval _ = ts
  rw [two_eval ts]
  rfl

/-- The residuals certify the actual signed tree columns once their fixed
views are identified with the native owner IDs and column entries. -/
theorem checks_of_pass {A B : Type} (T : SignedTree A B) (ν : T.Node)
    (coord : A ⊕ B ≃ Fin width) (node : T.Node ≃ Fin nodes) (col : T.Column ≃ Fin cols)
    (w : Tensor P)
    (owner_eq : TreeCandidate.Program.read p.columnOwner w = fun u => ((node (T.columnNode (col.symm (u 0)))).val : ℤ))
    (columns_eq : TreeCandidate.Program.read p.columns w = fun u => T.column (col.symm (u 1)) (coord.symm (u 0)))
    (pass : ∀ (x : Fin width → ℝ) (ε : ℝ), 0 < ε → (p.region (node ν).val).Mem w (tests x ε)) :
    EnclosureChecks T ν (p.decode w) coord node col (TreeCandidate.Program.read p.placeRe w) (TreeCandidate.Program.read p.placeIm w) := by
  have checked (x : Fin width → ℝ) (ε : ℝ) (positive : 0 < ε) :
      (indexRegion p.realIndex).Mem w (tests x ε) ∧ (indexRegion p.imagIndex).Mem w (tests x ε) ∧
      (rowsRegion p).Mem w (tests x ε) ∧ (errorsRegion p).Mem w (tests x ε) ∧
      (formsRegion p).Mem w (tests x ε) ∧ (pivotsRegion p).Mem w (tests x ε) ∧
      (columnsRegion p (node ν).val).Mem w (tests x ε) := by
    simpa only [region, Region.inter_mem] using pass x ε positive
  have indices := checked 0 1 zero_lt_one
  refine
    { indices := ⟨(indexRegion_mem _ _ _).mp indices.1, (indexRegion_mem _ _ _).mp indices.2.1⟩
      rows := fun ε hε => (p.rowsRegion_mem _ _ _).mp (checked 0 ε hε).2.2.1
      errors := fun ε hε => (p.errorsRegion_mem _ _ _).mp (checked 0 ε hε).2.2.2.1
      forms := fun x ε hε => (p.formsRegion_mem _ _ _).mp (checked x ε hε).2.2.2.2.1
      pivots := fun ε hε => (p.pivotsRegion_mem _ _ _).mp (checked 0 ε hε).2.2.2.2.2.1
      columns := ?_ }
  intro ε hε
  have placement_eq : p.placement w =
      projectedPlacementTables T (p.decode w).factor node coord col (p.decode w).coordinates
        (p.decode w).row.minusCols (TreeCandidate.Program.read p.placeRe w) (TreeCandidate.Program.read p.placeIm w) := by
    unfold placement projectedPlacementTables
    rw [owner_eq, columns_eq]
  have positive := (p.columnsRegion_mem w 0 ε _).mp (checked 0 ε hε).2.2.2.2.2.2
  rw [placement_eq] at positive
  exact positive

end ComplexPrograms
end
end AlpogeBuckmaster.Translation.ComplexNode
