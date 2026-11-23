import Translation.CellReductionCreditScalar
import Translation.CellCalculusRecord
import Auxiliary.ShiftMesh

namespace AlpogeBuckmaster.Translation.CellReductionCredit
open NumericalCertificates RealNode Breakdown.CertCell Breakdown.CellCert.CellAnalysis
open CellCalculusRecord (PatchLayout)
open TensorMap (pipeMaps_eval)
noncomputable section

private def vectorAt (f : TensorMap [P] [Vec n]) (i : Fin n) : ScalarMap P :=
  f.pipeMaps (tensorMap [a] =>
    letTensor r : R0 := ShiftEnclosure.readAt a i;
    yieldTensors [r])

private theorem vectorAt_eval (f : TensorMap [P] [Vec n]) (w : Tensor P) (i : Fin n) :
    scalarAt (vectorAt f i) w = (CellCalculusRecord.project f w) (vecCoord i) := by
  unfold scalarAt vectorAt
  rw [pipeMaps_eval, CellCalculusRecord.projection_tuple]
  change (ShiftEnclosure.readAt (.here : Slot [Vec n] _) i).eval
    (.cons (CellCalculusRecord.project f w) .nil) scalarCoord = _
  rw [ShiftEnclosure.readAt_eval]
  simp [ShiftEnclosure.packedEntry,i.isLt]
  rfl

def boxAt (f : TensorMap [P] [R0,R0,R0,R0]) (i : Fin 4) : ScalarMap P :=
  f.pipeMaps (.ret (.cons (![.here,.next .here,.next (.next .here),.next (.next (.next .here))] i) .nil))

private theorem boxAt_eval (f : TensorMap [P] [R0,R0,R0,R0]) (w : Tensor P) (B : CellBox)
    (eq : f.eval (.cons w .nil) =
      .cons (fun _ => B.r₁) (.cons (fun _ => B.r₂) (.cons (fun _ => B.z₁) (.cons (fun _ => B.z₂) .nil))))
    (i : Fin 4) : scalarAt (boxAt f i) w = ![B.r₁,B.r₂,B.z₁,B.z₂] i := by
  unfold scalarAt boxAt
  rw [pipeMaps_eval,eq]
  fin_cases i <;> rfl

/-- Each finite rectangle has a declared owner in the original cell mesh.
The two coordinate grids are projections of the same parent tensor. -/
structure CoverProgram (P : TensorTy) (cells : ℕ) where
  nr : ℕ
  nz : ℕ
  radial : TensorMap [P] [Vec (nr+2)]
  height : TensorMap [P] [Vec (nz+2)]
  owner : Fin (nr+1) → Fin (nz+1) → Fin cells

def CoverProgram.edges (c : CoverProgram P n) (p : PatchLayout P) : List (Region P [R0]) :=
  [weak (vectorAt c.radial 0) (vectorAt p.knots 0),
   weak (vectorAt p.knots (Fin.last p.segments)) (vectorAt c.radial (Fin.last (c.nr+1))),
   weak (vectorAt c.height 0) (constant 0),
   weak p.height (vectorAt c.height (Fin.last (c.nz+1)))]

def CoverProgram.rectangle (c : CoverProgram P n) (walls : Fin n → TensorMap [P] [R0,R0,R0,R0])
    (i : Fin (c.nr+1)) (j : Fin (c.nz+1)) : List (Region P [R0]) :=
  let b := walls (c.owner i j)
  [weak (boxAt b 0) (vectorAt c.radial i.castSucc),
   weak (vectorAt c.radial i.succ) (boxAt b 1),
   weak (boxAt b 2) (vectorAt c.height j.castSucc),
   weak (vectorAt c.height j.succ) (boxAt b 3)]

def CoverProgram.checks (c : CoverProgram P n) (p : PatchLayout P)
    (walls : Fin n → TensorMap [P] [R0,R0,R0,R0]) : List (Region P [R0]) :=
  c.edges p ++ (List.finRange (c.nr+1)).flatMap (fun i =>
    (List.finRange (c.nz+1)).flatMap (fun j => c.rectangle walls i j))

def CoverProgram.decode (c : CoverProgram P n) (w : Tensor P) (M : CellMesh) (count : M.count = n) :
    CreditEval.PatchCover M c.nr c.nz where
  radial i := scalarAt (vectorAt c.radial i) w
  height j := scalarAt (vectorAt c.height j) w
  owner i j := (c.owner i j).cast count.symm

/-- Use the physical row endpoints when testing enclosure in the mesh. -/
theorem CoverProgram.checked (c : CoverProgram P n) (p : PatchLayout P)
    (walls : Fin n → TensorMap [P] [R0,R0,R0,R0]) (rs : List (Region P [R0]))
    (w : (scalarCertificate rs).witness) (M : CellMesh) (count : M.count = n)
    (contains : ∀ r ∈ c.checks p walls, r ∈ rs)
    (wall_eq : ∀ K, let B := M.box (K.cast count.symm)
      (walls K).eval (.cons w.val .nil) =
        .cons (fun _ => B.r₁) (.cons (fun _ => B.r₂) (.cons (fun _ => B.z₁) (.cons (fun _ => B.z₂) .nil)))) :
    (c.decode w.val M count).Checks (p.decode w.val) := by
  have edge (r : Region P [R0]) (h : r ∈ c.edges p) : r ∈ rs :=
    contains r (List.mem_append_left _ h)
  have rect (i : Fin (c.nr+1)) (j : Fin (c.nz+1)) (r : Region P [R0])
      (h : r ∈ c.rectangle walls i j) : r ∈ rs :=
    contains r (List.mem_append_right _ (List.mem_flatMap.mpr ⟨i,List.mem_finRange i,
      List.mem_flatMap.mpr ⟨j,List.mem_finRange j,h⟩⟩))
  have weakEdge (a b : ScalarMap P) (h : weak a b ∈ c.edges p) :=
    weak_of_witness rs w a b (edge _ h)
  have weakRect (i : Fin (c.nr+1)) (j : Fin (c.nz+1)) (a b : ScalarMap P)
      (h : weak a b ∈ c.rectangle walls i j) :=
    weak_of_witness rs w a b (rect i j _ h)
  constructor
  · let a := scalarAt (vectorAt c.radial 0) w.val
    have h := weakEdge (vectorAt c.radial 0) (vectorAt p.knots 0) (by simp [CoverProgram.edges])
    exact Eq.mp (congrArg (CreditEval.WeakOrder a) (vectorAt_eval p.knots w.val 0)) h
  · let b := scalarAt (vectorAt c.radial (Fin.last (c.nr+1))) w.val
    have h := weakEdge (vectorAt p.knots (Fin.last p.segments)) (vectorAt c.radial (Fin.last (c.nr+1)))
      (by simp [CoverProgram.edges])
    exact Eq.mp (congrArg (fun a => CreditEval.WeakOrder a b)
      (vectorAt_eval p.knots w.val (Fin.last p.segments))) h
  · change CreditEval.WeakOrder (scalarAt (vectorAt c.height 0) w.val) 0
    simpa only [constant_eval,Int.cast_zero] using
      weakEdge (vectorAt c.height 0) (constant 0) (by simp [CoverProgram.edges])
  · exact weakEdge p.height _ (by simp [CoverProgram.edges])
  · intro i j
    let K := c.owner i j
    let B := M.box (K.cast count.symm)
    have endpt (a : Fin 4) : scalarAt (boxAt (walls K) a) w.val = ![B.r₁,B.r₂,B.z₁,B.z₂] a :=
      boxAt_eval _ _ _ (wall_eq K) a
    have lo := weakRect i j (boxAt (walls K) 0) (vectorAt c.radial i.castSucc)
      (by simp [CoverProgram.rectangle,K])
    have hi := weakRect i j (vectorAt c.radial i.succ) (boxAt (walls K) 1)
      (by simp [CoverProgram.rectangle,K])
    have bottom := weakRect i j (boxAt (walls K) 2) (vectorAt c.height j.castSucc)
      (by simp [CoverProgram.rectangle,K])
    have top := weakRect i j (vectorAt c.height j.succ) (boxAt (walls K) 3)
      (by simp [CoverProgram.rectangle,K])
    exact ⟨Eq.mp (congrArg (fun v => CreditEval.WeakOrder v (scalarAt (vectorAt c.radial i.castSucc) w.val))
          (endpt 0)) lo,
      Eq.mp (congrArg (CreditEval.WeakOrder (scalarAt (vectorAt c.radial i.succ) w.val)) (endpt 1)) hi,
      Eq.mp (congrArg (fun v => CreditEval.WeakOrder v (scalarAt (vectorAt c.height j.castSucc) w.val))
          (endpt 2)) bottom,
      Eq.mp (congrArg (CreditEval.WeakOrder (scalarAt (vectorAt c.height j.succ) w.val)) (endpt 3)) top⟩

end
end AlpogeBuckmaster.Translation.CellReductionCredit
