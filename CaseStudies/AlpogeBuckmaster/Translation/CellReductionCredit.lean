import Translation.CellReductionCreditSlope
import Translation.CellReductionCreditBottom
import Translation.CellReductionCreditDatum
import Translation.CellReductionCreditPatch
import Translation.TreeCandidateRecord
import Translation.CellHypothesisCredit

namespace AlpogeBuckmaster.Translation.CellReductionCredit
open NumericalCertificates RealNode Breakdown.CertCell
open CellCalculusRecord (FiniteLayout)
open TreeCandidate.Packed (creditIndex creditPatchWithPins_at)
noncomputable section

variable {P : TensorTy} {shift : RowShift.Layout n}
variable {l : FiniteLayout P shift k}

/-- Credit checks need only the existing native patch and the finite views
of the cover grid and local side coefficients. -/
structure Program (l : FiniteLayout P shift k) (t g : ℕ) where
  testFits : ∀ j : Fin l.patchCount, (l.patch j).tests ≤ t
  dataFits : ∀ j : Fin l.patchCount, (l.patch j).dataCount ≤ g
  cover : Fin l.patchCount → CoverProgram P n
  datum : ∀ j : Fin l.patchCount, Fin (l.patch j).dataCount → DatumProgram P (l.patch j)

def Program.planar (a : Program l t g) (j : Fin l.patchCount) : PlanarProgram P t g :=
  ⟨l.patch j,a.testFits j,a.dataFits j,slopeProjection (l.patch j),bottomProjection (l.patch j),sideTraceProjection (l.patch j)⟩

def Program.scalarRegions (a : Program l t g) : List (Region P [R0]) :=
  (List.finRange l.patchCount).flatMap fun j =>
    (a.cover j).checks (l.patch j) l.toLayout.endpoints ++
      (List.finRange (l.patch j).dataCount).flatMap (fun d => (a.datum j d).checks d)

/-- The same candidate supplies all the patch tests. The tag keeps direction
queries available independently of the scalar cover checks. -/
def Program.certificate (a : Program l t g) :
    Certificate P (CellReduction.JointTests (Tests t g) [R0]) :=
  let view := CellReduction.identityView P
  CellReduction.join view view (CellReductionCredit.certificate a.planar) (scalarCertificate a.scalarRegions)

def Program.planarWitness (a : Program l t g) (w : a.certificate.witness) :
    (CellReductionCredit.certificate a.planar).witness :=
  CellReduction.firstWitness _ _ _ _ w

def Program.scalarWitness (a : Program l t g) (w : a.certificate.witness) :
    (scalarCertificate a.scalarRegions).witness :=
  CellReduction.lastWitness _ _ _ _ w

/-- Add the credit queries to a certificate on any fixed projection of the
same parent tensor. -/
def Program.withBase (a : Program l t g) (baseView : TensorMap [P] [Q])
    (base : Certificate Q qs) :
    Certificate P (CellReduction.JointTests qs (CellReduction.JointTests (Tests t g) [R0])) :=
  CellReduction.join baseView (CellReduction.identityView P) base a.certificate

def Program.baseWitness (a : Program l t g) (baseView : TensorMap [P] [Q])
    (base : Certificate Q qs) (w : (a.withBase baseView base).witness) : base.witness :=
  CellReduction.firstWitness _ _ _ _ w

def Program.creditWitness (a : Program l t g) (baseView : TensorMap [P] [Q])
    (base : Certificate Q qs) (w : (a.withBase baseView base).witness) : a.certificate.witness :=
  CellReduction.lastWitness _ _ _ _ w

@[simp] theorem Program.baseWitness_val (a : Program l t g) (baseView : TensorMap [P] [Q])
    (base : Certificate Q qs) (w : (a.withBase baseView base).witness) :
    (a.baseWitness baseView base w).val = CellCalculusRecord.project baseView w.val := rfl

@[simp] theorem Program.creditWitness_val (a : Program l t g) (baseView : TensorMap [P] [Q])
    (base : Certificate Q qs) (w : (a.withBase baseView base).witness) :
    (a.creditWitness baseView base w).val = w.val := rfl

private theorem cover_in (a : Program l t g) (j : Fin l.patchCount) (r : Region P [R0])
    (mem : r ∈ (a.cover j).checks (l.patch j) l.toLayout.endpoints) : r ∈ a.scalarRegions :=
  List.mem_flatMap.mpr ⟨j,List.mem_finRange j,List.mem_append_left _ mem⟩

private theorem datum_in (a : Program l t g) (j : Fin l.patchCount) (d : Fin (l.patch j).dataCount)
    (r : Region P [R0]) (mem : r ∈ (a.datum j d).checks d) : r ∈ a.scalarRegions :=
  List.mem_flatMap.mpr ⟨j,List.mem_finRange j,List.mem_append_right _
    (List.mem_flatMap.mpr ⟨d,List.mem_finRange d,mem⟩)⟩

private def boxEndpoints (B : Breakdown.CellCert.CellAnalysis.CellBox) : Tuple Tensor [R0,R0,R0,R0] :=
  .cons (fun _ => B.r₁) (.cons (fun _ => B.r₂) (.cons (fun _ => B.z₁) (.cons (fun _ => B.z₂) .nil)))

private theorem box_cast {A B : CellMesh} (same : A = B) (i : Fin A.count) :
    A.box i = B.box (i.cast (congrArg CellMesh.count same)) := by
  subst B
  rfl

private theorem datum_transport {L : Breakdown.CellCert.CellFormula.CellLayout} {S Q : Bridge.CreditPatch}
    (same : S = Q) (d : Fin S.dataCount) (x : L.Datum)
    (m : ℕ) (lattice : ℤ × ℤ) (id : L.Datum ↪ ℤ)
    (h : let i := d.cast (congrArg Bridge.CreditPatch.dataCount same)
      CreditEval.HarmonicChecks m lattice Q.label ∧
        ∃ t : CreditEval.PlaneSideSource L,
          CreditEval.PlaneSideChecks t (Q.segment (Q.dataOf i).1) (Q.dataOf i).2 x lattice.1 id) :
    CreditEval.HarmonicChecks m lattice S.label ∧
      ∃ t : CreditEval.PlaneSideSource L,
        CreditEval.PlaneSideChecks t (S.segment (S.dataOf d).1) (S.dataOf d).2 x lattice.1 id := by
  subst Q
  exact h

/-- Identify each projected datum with the native face in the packed tree.
The planar formulas, patch cover, and datum comparisons are checked separately. -/
structure Program.Links (a : Program l t g) (w : Tensor P)
    (D : CellLayerData k C nE nM) (same : l.toLayout.mesh w = D.mesh)
    (s : TreeCandidate.Layout (l.decodeWithPins w D same)) (d : TreeCandidate.Tables s) where
  datum : let R := l.decodeWithPins w D same
    ∀ j r, let j₀ := creditIndex l w D same j
    let r₀ := r.cast (congrArg Bridge.CreditPatch.dataCount (creditPatchWithPins_at l w D same j))
    (a.datum j₀ r₀).Links w (CreditEval.datumLayout R j r) (R.creditCoord j r).2
      D.azimuthOrder (R.creditCoord j r).1.1
      (CreditEval.leafDatumId (TreeCandidate.leafLayout s d) (R.creditOwner j r) (R.creditCoord j r).1)

/-- Passing the finite credit tests supplies the hypotheses consumed by the
paper's cell hypothesis for the exact tree tables. -/
def Program.checked (a : Program l t g) (w : a.certificate.witness)
    (D : CellLayerData k C nE nM) (same : l.toLayout.mesh w.val = D.mesh)
    (s : TreeCandidate.Layout (l.decodeWithPins w.val D same)) (d : TreeCandidate.Tables s)
    (links : a.Links w.val D same s d) :
    AlpogeBuckmaster.Translation.CellHypothesis.CreditChecks s d := by
  let R := l.decodeWithPins w.val D same
  let sw := a.scalarWitness w
  refine ⟨?_,?_,?_⟩
  · intro j
    let jp := creditIndex l w.val D same j
    have planar : (a.planar jp).Links w.val :=
      ⟨congrArg (fun xs : Tuple Tensor [R0] => xs.get .here)
        (slopeProjection_eval (l.patch jp) w.val),bottomProjection_eval (l.patch jp) w.val,sideTraceProjection_eval (l.patch jp) w.val⟩
    exact patch_at (l.patch jp) w.val (R.creditPatch j) (creditPatchWithPins_at l w.val D same j)
      ((TreeCandidate.leafTables s d).credit j) (fun _ => rfl)
      (planar_of_witness a.planar (a.planarWitness w) jp planar)
  · intro j r
    let jp := creditIndex l w.val D same j
    let patch_eq := creditPatchWithPins_at l w.val D same j
    let rp := r.cast (congrArg Bridge.CreditPatch.dataCount patch_eq)
    let e := TreeCandidate.leafLayout s d
    let id := CreditEval.leafDatumId e (R.creditOwner j r) (R.creditCoord j r).1
    let L := CreditEval.datumLayout R j r
    have checked := (a.datum jp rp).checked rp a.scalarRegions sw
      (fun q h => datum_in a jp rp q h) L (R.creditCoord j r).2 D.azimuthOrder
      (R.creditCoord j r).1.1 id (links.datum j r)
    have native := datum_transport patch_eq r (R.creditCoord j r).2 D.azimuthOrder
      (R.creditCoord j r).1.1 id checked
    exact ⟨Classical.choose native.2,id,native.1,Classical.choose_spec native.2⟩
  · intro j
    let jp := creditIndex l w.val D same j
    let c := a.cover jp
    let count : D.mesh.count = n := congrArg CellMesh.count same.symm
    let g := c.decode w.val D.mesh count
    have walls (K : Fin n) : (l.toLayout.endpoints K).eval (.cons w.val .nil) =
        let B := D.mesh.box (K.cast count.symm)
        .cons (fun _ => B.r₁) (.cons (fun _ => B.r₂) (.cons (fun _ => B.z₁) (.cons (fun _ => B.z₂) .nil))) := by
      exact (l.toLayout.endpoints_eq w.val K).trans (congrArg boxEndpoints (box_cast same K))
    have checked := c.checked (l.patch jp) l.toLayout.endpoints a.scalarRegions sw D.mesh count
      (fun q h => cover_in a jp q h) walls
    exact ⟨c.nr,c.nz,g,Eq.mp (congrArg g.Checks (creditPatchWithPins_at l w.val D same j).symm) checked⟩

/-- Specialize the previous adapter to tree tables read by a fixed map on
the same parent tensor as the patch certificate. -/
def Program.checkedPacked (a : Program l t g) (w : a.certificate.witness)
    (D : CellLayerData k C nE nM) (same : l.toLayout.mesh w.val = D.mesh)
    (s : TreeCandidate.Layout (l.decodeWithPins w.val D same)) (c : TreeCandidate.Packed.Codes s)
    (treeMap : TensorMap [P] [TreeCandidate.Packed.Data s c])
    (links : a.Links w.val D same s
      (TreeCandidate.Packed.tables s c (CellCalculusRecord.project treeMap w.val))) :
    AlpogeBuckmaster.Translation.CellHypothesis.CreditChecks s
      (TreeCandidate.Packed.tables s c (CellCalculusRecord.project treeMap w.val)) :=
  a.checked w D same s _ links

end
end AlpogeBuckmaster.Translation.CellReductionCredit
