import Translation.AssemblyEliminationMatrixProgram
import Translation.AssemblyEliminationScalarProgram

namespace AlpogeBuckmaster.Translation.AssemblyCellBlocks.Packed
open NumericalCertificates RealNode ComplexNode TreeCandidate.Program CellPolynomials
open Breakdown.CertCell CellCalculus CellCalculusRecord Assembly
open Breakdown.CellCert.CellAnalysis
open TreeCandidate.Packed (fieldOffset realScalar)
open private fields from Translation.AssemblyCellBlockPack
open private realEntry matrixEntry_read start staticTable zeroScalar evalScalar
  from Translation.AssemblyEliminationScalarProgram
noncomputable section

set_option maxHeartbeats 950000

private abbrev WallInputs := [R0,R0,R0,R0]

private def positiveCharge : TensorMap [R0,R0,R0] [R0] :=
  tensorMap [va,vp,vl] =>
    letTensor out : R0 := ∑ᵀ over [va,vp,vl] =>
      let charge := va+vp+vl;
      (charge + |charge|)/2;
    yieldTensors [out]

private def eigenValue (n : ℕ) (radial : Bool) : TensorMap [R0,R0] [R0] :=
  tensorMap [lo,hi] =>
    letTensor out : R0 := ∑ᵀ over [lo,hi] =>
      let q := Expr.toReal (.integer n);
      if radial then q * (q+2-lo/lo) * (2/(hi-lo))^2
      else q * (q+1) * (2/(hi-lo))^2;
    yieldTensors [out]

private def chargeRatio : TensorMap [R0,R0] [C0] :=
  tensorMap [charge,lambda] =>
    letTensor v : C0 := ∑ᵀ over [charge,lambda] => Expr.toComplex (charge/lambda);
    yieldTensors [v]

private def chargeArgs : TensorMap [R0,R0,R0,R0,R0,R0,R0] [R0,R0,R0] :=
  .ret (.cons .here (.cons (.next .here) (.cons (.next (.next .here)) .nil)))

private def wallArgs (radial : Bool) :
    TensorMap [R0,R0,R0,R0,R0,R0,R0] [R0,R0] :=
  if radial then .ret (.cons (.next (.next (.next .here))) (.cons (.next (.next (.next (.next .here)))) .nil))
  else .ret (.cons (.next (.next (.next (.next (.next .here)))))
    (.cons (.next (.next (.next (.next (.next (.next .here)))))) .nil))

/-- Divide the native velocity allowance by the axis-specific eigenvalue. -/
def topScalar (n : ℕ) (radial : Bool) : TensorMap [R0,R0,R0,R0,R0,R0,R0] [C0] :=
  ((chargeArgs.pipeMaps positiveCharge).pairMaps ((wallArgs radial).pipeMaps (eigenValue n radial))).pipeMaps
    chargeRatio

private theorem positiveCharge_eval (va vp vl : ℝ) (o : Coord []) :
    (positiveCharge.eval (.cons (fun _ => va) (.cons (fun _ => vp) (.cons (fun _ => vl) .nil)))).get .here o =
      max (va+vp+vl) 0 := by
  let _ : Unique (Coord []) := ⟨⟨o⟩,fun x => funext fun i => Fin.elim0 i⟩
  let c := va+vp+vl
  change (∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [], (c+Real.sqrt (c^2))/2) = max c 0
  simp only [Fintype.sum_unique, Real.sqrt_sq_eq_abs]
  rcases le_total c 0 with h | h
  · rw [abs_of_nonpos h, max_eq_right h]
    ring
  · rw [abs_of_nonneg h, max_eq_left h]
    ring

private theorem eigenValue_eval (n : ℕ) (radial : Bool) (B : CellBox) (o : Coord []) :
    let lo := if radial then B.r₁ else B.z₁
    let hi := if radial then B.r₂ else B.z₂
    ((eigenValue n radial).eval (.cons (fun _ => lo) (.cons (fun _ => hi) .nil))).get .here o =
      if radial then radialEigen B n else heightEigen B n := by
  let _ : Unique (Coord []) := ⟨⟨o⟩,fun x => funext fun i => Fin.elim0 i⟩
  let q : ℝ := n
  cases radial
  · change (∑ _ : Coord [], ∑ _ : Coord [], q * (q+1) * (2/(B.z₂-B.z₁))^2) = _
    rw [Fintype.sum_unique,Fintype.sum_unique]
    rfl
  · change (∑ _ : Coord [], ∑ _ : Coord [], q * (q+2-B.r₁/B.r₁) * (2/(B.r₂-B.r₁))^2) =
      radialEigen B n
    rw [Fintype.sum_unique,Fintype.sum_unique, radialEigen]
    by_cases h : B.r₁ = 0
    · rw [ite_eq_left h,h,zero_div,sub_zero]
    · rw [ite_eq_right h,div_self h]
      ring

private theorem chargeRatio_eval (a b : Tensor R0) (o : Coord []) :
    (chargeRatio.eval (.cons a (.cons b .nil))).get .here o = ((a o / b o : ℝ) : ℂ) := by
  let _ : Unique (Coord []) := ⟨⟨o⟩,fun x => funext fun i => Fin.elim0 i⟩
  change (∑ x : Coord [], ∑ y : Coord [], ((a x / b y : ℝ) : ℂ)) = _
  rw [Fintype.sum_unique,Fintype.sum_unique]
  rfl

theorem topScalar_eval (n : ℕ) (radial : Bool) (B : CellBox) (va vp vl : ℝ) (o : Coord []) :
    ((topScalar n radial).eval (.cons (fun _ => va) (.cons (fun _ => vp) (.cons (fun _ => vl)
      (.cons (fun _ => B.r₁) (.cons (fun _ => B.r₂) (.cons (fun _ => B.z₁)
        (.cons (fun _ => B.z₂) .nil)))))))).get .here o =
      ((max (va + vp + vl) 0 / (if radial then radialEigen B n else heightEigen B n) : ℝ) : ℂ) := by
  unfold topScalar
  rw [TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval, TensorMap.pipeMaps_eval, TensorMap.pipeMaps_eval]
  cases radial
  · exact (chargeRatio_eval _ _ o).trans
      (congrArg₂ (fun a b : ℝ => ((a/b : ℝ) : ℂ)) (positiveCharge_eval va vp vl o) (eigenValue_eval n false B o))
  · exact (chargeRatio_eval _ _ o).trans
      (congrArg₂ (fun a b : ℝ => ((a/b : ℝ) : ℂ)) (positiveCharge_eval va vp vl o) (eigenValue_eval n true B o))

def tailValueView (p : CellPlan n) (v : p.Inputs P vars k) (K : Fin n) (ι : Label) (j : Fin 8) :
    Values P R0 :=
  if h : ι ∈ p.modes K then realEntry p v K 12 ((p.modeIndex K ⟨ι,h⟩).val*8 + j.val)
  else zeroScalar

private theorem tailValueView_eq (p : CellPlan n) (v : p.Inputs P vars k) (w : Tensor P)
    (K : Fin n) (ι : Label) (j : Fin 8) :
    evalScalar (TreeCandidate.Program.read (tailValueView p v K ι j) w) =
      realColumn (p.cell vars K) (staticTable p v w K).tailBudget j ι := by
  by_cases h : ι ∈ p.modes K
  · have h' : ι ∈ (p.cell vars K).modes := h
    rw [tailValueView, dite_eq_left h, realEntry, read_pipeMaps, realColumn,
      CellAxes.lookup_of_mem _ _ _ h']
    let off := fieldOffset (start p vars K) (fields (p.cell vars K)) 12
    let i := p.modeIndex K ⟨ι,h⟩
    let a := TreeCandidate.Program.read v.blocks w
    change evalScalar (TreeCandidate.Program.read (realScalar (off+(i.val*8+j.val))) a) =
      TreeCandidate.Program.read (TreeCandidate.Packed.realMatrix off) a (pairCoord i j)
    rw [← Nat.add_assoc]
    exact matrixEntry_read a off i j
  · have h' : ι ∉ (p.cell vars K).modes := h
    simp only [tailValueView, dite_eq_right h, realColumn, CellAxes.lookup_of_not_mem _ _ _ h']
    rfl

/-- Compute one nonzero diagonal entry of the native top block. -/
def topChargeView (p : CellPlan n) (v : p.Inputs P vars k) (walls : TensorMap [P] WallInputs)
    (K : Fin n) (ι : Label) (degree : ℕ) (radial : Bool) : Values P C0 :=
  ((collect (.cons (tailValueView p v K ι 2) (.cons (tailValueView p v K ι 4)
    (.cons (tailValueView p v K ι 6) .nil)))).pairMaps walls).pipeMaps (topScalar degree radial)

theorem topChargeView_at {shift : RowShift.Layout n} (l : FiniteLayout P shift k) (w : Tensor P)
    (D : CellLayerData k C e m) (same : l.toLayout.mesh w = D.mesh)
    (p : CellPlan n) (v : p.Inputs P l.rowCount k) (K : Fin D.mesh.count)
    (ι : Label) (degree : ℕ) (radial : Bool) (o : Coord []) :
    let index : Fin n := K.cast (congrArg CellMesh.count same).symm
    let box := D.mesh.box K
    let b := budget (p.axes l w D same) (v.blockTables l w D same) K ι
    TreeCandidate.Program.read (topChargeView p v (l.toLayout.endpoints index) index ι degree radial) w o =
      ((b.velCharge / (if radial then radialEigen box degree else heightEigen box degree) : ℝ) : ℂ) := by
  intro index box b
  have box_eq {M N : CellMesh} (eq : M = N) (i : Fin N.count) :
      M.box (i.cast (congrArg CellMesh.count eq).symm) = N.box i := by
    subst N
    rfl
  have ends := l.toLayout.endpoints_eq w index
  have e : (l.toLayout.mesh w).box index = box := box_eq same K
  rw [e] at ends
  unfold topChargeView TreeCandidate.Program.read
  rw [TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval, ends]
  simp only [collect_cons_eval, collect_nil_eval]
  let value (j : Fin 8) := evalScalar (TreeCandidate.Program.read (tailValueView p v index ι j) w)
  have tensor (j : Fin 8) :
      TreeCandidate.Program.read (tailValueView p v index ι j) w = fun _ => value j := by
    funext a
    exact congrArg _ (funext fun i => Fin.elim0 i)
  have exactEntry (j : Fin 8) : value j = realColumn ((p.axes l w D same).cell K)
      (v.blockTables l w D same K).tailBudget j ι :=
    (tailValueView_eq p v w index ι j).trans
      (congrArg (fun q : (p.cell l.rowCount index).Tables =>
        realColumn (p.cell l.rowCount index) q.tailBudget j ι) (v.blockTables_static l w D same K)).symm
  rw [tensor 2, tensor 4, tensor 6]
  refine (topScalar_eval degree radial box (value 2) (value 4) (value 6) o).trans ?_
  rw [exactEntry 2, exactEntry 4, exactEntry 6]
  rfl

end
end AlpogeBuckmaster.Translation.AssemblyCellBlocks.Packed
