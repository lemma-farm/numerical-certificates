import Translation.CellReductionCreditCover
import Auxiliary.RealNodeTables

namespace AlpogeBuckmaster.Translation.CellReductionCredit
open NumericalCertificates RealNode Breakdown.CertCell Breakdown.CellCert.CellFormula Breakdown.CellCert.CellAnalysis
open CellCalculusRecord (PatchLayout)
open private vectorAt vectorAt_eval boxAt_eval from Translation.CellReductionCreditCover
open TensorMap (pipeMaps_eval)
noncomputable section

private def matrixAt (m : TensorMap [P] [Mat a b]) (i : Fin a) (j : Fin b) : ScalarMap P :=
  m.pipeMaps (tensorMap [x] =>
    letTensor r : R0 := ∑ᵀ over [x[u,v] as z] => δ[u,.integer i.val] * δ[v,.integer j.val] * z;
    yieldTensors [r])

private theorem matrixAt_eval (m : TensorMap [P] [Mat a b]) (w : Tensor P) (i : Fin a) (j : Fin b) :
    scalarAt (matrixAt m i j) w = (CellCalculusRecord.project m w) (pairCoord i j) := by
  unfold scalarAt matrixAt
  rw [pipeMaps_eval,CellCalculusRecord.projection_tuple]
  change (∑ o : Coord [a,b], (((if ((o 0).val : ℤ) - i.val = 0 then 1 else 0 : ℤ) : ℝ)) *
    (((if ((o 1).val : ℤ) - j.val = 0 then 1 else 0 : ℤ) : ℝ)) * CellCalculusRecord.project m w o) = _
  rw [← sum_delta_matrix (CellCalculusRecord.project m w) i j]
  refine Finset.sum_congr rfl fun o _ => ?_
  by_cases h : ((o 1).val : ℤ) = j.val
  · rw [ite_eq_left (sub_eq_zero.mpr h), ite_eq_left (sub_eq_zero.mpr h.symm)]
    simp only [Int.cast_one,mul_one]
  · rw [ite_eq_right (fun e => h (sub_eq_zero.mp e)), ite_eq_right (fun e => h (sub_eq_zero.mp e).symm)]
    simp only [Int.cast_zero,mul_zero,zero_mul]

private def extended (m : TensorMap [P] [Vec n]) (i : Fin b) : ScalarMap P :=
  if h : i.val < n then vectorAt m ⟨i.val,h⟩ else constant 0

private theorem extended_eval (m : TensorMap [P] [Vec n]) (w : Tensor P) (i : Fin b) :
    scalarAt (extended m i) w =
      if h : i.val < n then CellCalculusRecord.project m w (vecCoord ⟨i.val,h⟩) else 0 := by
  by_cases h : i.val < n <;> simp [extended,h,vectorAt_eval]

private theorem extend_sum {n b : ℕ} (f : Fin n → ℝ) (bound : n ≤ b) (r : ℝ) :
    (∑ i : Fin b, (if h : i.val < n then f ⟨i.val,h⟩ else 0) * r^i.val) =
      ∑ i : Fin n, f i * r^i.val := by
  let g (i : ℕ) := (if h : i < n then f ⟨i,h⟩ else 0) * r^i
  rw [Fin.sum_univ_eq_sum_range g, ←Finset.sum_subset (Finset.range_mono bound)]
  · rw [← Fin.sum_univ_eq_sum_range g]
    exact Finset.sum_congr rfl (fun i _ => by simp [g,i.isLt])
  · intro i _ no
    simp [g,show ¬ i < n from fun h => no (Finset.mem_range.mpr h)]

/-- A concrete side test is checked as a finite coefficient vector against
the compact patch table. Static flags record the native mode and coordinate. -/
structure DatumProgram (P : TensorTy) (p : PatchLayout P) where
  terms : ℕ
  fits : terms ≤ p.dr+4
  harmonic : Bool
  mode : Bool
  coordinate : Bool
  horizontal : Bool
  bounds : TensorMap [P] [R0,R0,R0,R0]
  coefficients : TensorMap [P] [Vec terms]

def DatumProgram.basic (q : DatumProgram P p) (d : Fin p.dataCount) : List (Region P [R0]) :=
  let j := (p.dataOf d).1
  [flag q.harmonic,flag q.mode,flag q.coordinate,flag q.horizontal,
   weak (boxAt q.bounds 0) (constant 0),weak (constant 0) (boxAt q.bounds 0),
   positive (boxAt q.bounds 1),
   weak (boxAt q.bounds 2) (vectorAt p.knots j.castSucc),
   weak (vectorAt p.knots j.castSucc) (boxAt q.bounds 2),
   weak (boxAt q.bounds 3) (vectorAt p.knots j.succ),
   weak (vectorAt p.knots j.succ) (boxAt q.bounds 3)]

private def sideCoefficient (p : PatchLayout P) (d : Fin p.dataCount) (i : Fin (p.dr+4)) : ScalarMap P :=
  matrixAt (p.sideCoef (p.dataOf d).1) (p.dataOf d).2 i

def DatumProgram.coeffChecks (q : DatumProgram P p) (d : Fin p.dataCount) (i : Fin (p.dr+4)) :
    List (Region P [R0]) :=
  [weak (extended q.coefficients i) (sideCoefficient p d i), weak (sideCoefficient p d i) (extended q.coefficients i)]

def DatumProgram.checks (q : DatumProgram P p) (d : Fin p.dataCount) : List (Region P [R0]) :=
  q.basic d ++ (List.finRange (p.dr+4)).flatMap (q.coeffChecks d)

/-- Identify the primitive views with the fields of the actual native side.
The tested flags and coefficient comparisons remain the certificate's work. -/
structure DatumProgram.Links (q : DatumProgram P p) (w : Tensor P) (L : CellLayout)
    (x : L.Datum) (m : ℕ) (lattice : ℤ × ℤ) (id : L.Datum ↪ ℤ) where
  sourceMode : L.modes
  face : Fin L.segCount
  test : Fin (L.degSide+2)
  terms_eq : q.terms = test.val+1
  harmonic_eq : q.harmonic = decide (labelHarmonic m lattice = p.label)
  mode_eq : q.mode = decide ((sourceMode : ℤ) = lattice.1)
  coordinate_eq : q.coordinate = decide (id x = id (CellDatum.sideVelocity sourceMode face 2 test))
  horizontal_eq : q.horizontal = decide (¬ (L.segment face).radial)
  bounds_eq : q.bounds.eval (.cons w .nil) =
    let S := L.segment face
    .cons (fun _ => S.level) (.cons (fun _ => S.other) (.cons (fun _ => S.lo) (.cons (fun _ => S.hi) .nil)))
  coeff_eq : ∀ i : Fin (test.val+1), CellCalculusRecord.project q.coefficients w
    (vecCoord (i.cast terms_eq.symm)) = (L.segment face).testCoef test i

private theorem patch_test (p : PatchLayout P) (w : Tensor P) (d : Fin p.dataCount) (r : ℝ) :
    let Q := p.decode w
    (Q.segment (Q.dataOf d).1).test (Q.dataOf d).2 r =
      ∑ i : Fin (p.dr+4), scalarAt (sideCoefficient p d i) w * r^i.val := by
  intro Q
  simp only [sideCoefficient,matrixAt_eval]
  rfl

private theorem patch_lower (p : PatchLayout P) (w : Tensor P) (d : Fin p.dataCount) :
    let Q := p.decode w
    (Q.segment (Q.dataOf d).1).lower = scalarAt (vectorAt p.knots (p.dataOf d).1.castSucc) w := by
  simp only [vectorAt_eval]
  rfl

private theorem patch_upper (p : PatchLayout P) (w : Tensor P) (d : Fin p.dataCount) :
    let Q := p.decode w
    (Q.segment (Q.dataOf d).1).upper = scalarAt (vectorAt p.knots (p.dataOf d).1.succ) w := by
  simp only [vectorAt_eval]
  rfl

/-- The native datum and the patch test are certified using the same array
of physical side coefficients. -/
theorem DatumProgram.checked (q : DatumProgram P p) (d : Fin p.dataCount)
    (rs : List (Region P [R0])) (w : (scalarCertificate rs).witness)
    (contains : ∀ r ∈ q.checks d, r ∈ rs) (L : CellLayout) (x : L.Datum)
    (m : ℕ) (lattice : ℤ × ℤ) (id : L.Datum ↪ ℤ) (links : q.Links w.val L x m lattice id) :
    let Q := p.decode w.val
    CreditEval.HarmonicChecks m lattice Q.label ∧
      ∃ s : CreditEval.PlaneSideSource L,
        CreditEval.PlaneSideChecks s (Q.segment (Q.dataOf d).1) (Q.dataOf d).2 x lattice.1 id := by
  classical
  let Q := p.decode w.val
  let F := L.segment links.face
  let S := Q.segment (Q.dataOf d).1
  let source : CreditEval.PlaneSideSource L := ⟨links.sourceMode,links.face,links.test,
    fun i => CellCalculusRecord.project q.coefficients w.val (vecCoord (i.cast links.terms_eq.symm))⟩
  have basic (r : Region P [R0]) (h : r ∈ q.basic d) : r ∈ rs :=
    contains r (List.mem_append_left _ h)
  have bFlag (b : Bool) (h : flag b ∈ q.basic d) := flag_of_witness rs w b (basic _ h)
  have eqAt (a b : ScalarMap P) (ha : weak a b ∈ q.basic d) (hb : weak b a ∈ q.basic d) :=
    equal_of_witness rs w a b (basic _ ha) (basic _ hb)
  have hCoeffs (i : Fin (p.dr+4)) :
      scalarAt (sideCoefficient p d i) w.val = scalarAt (extended q.coefficients i) w.val := by
    apply (CreditEval.realEqual_iff _ _).1
    have has (r : Region P [R0]) (h : r ∈ q.coeffChecks d i) : r ∈ rs :=
      contains r (List.mem_append_right _ (List.mem_flatMap.mpr ⟨i,List.mem_finRange i,h⟩))
    exact equal_of_witness rs w _ _ (has _ (by simp [DatumProgram.coeffChecks]))
      (has _ (by simp [DatumProgram.coeffChecks]))
  have edges (i : Fin 4) : scalarAt (boxAt q.bounds i) w.val = ![F.level,F.other,F.lo,F.hi] i := by
    let B : CellBox := ⟨F.level,F.other,F.lo,F.hi⟩
    exact boxAt_eval _ _ B links.bounds_eq i
  have coeffSum (r : ℝ) : (S.test (Q.dataOf d).2 r) = source.test r := by
    rw [patch_test p w.val d]
    simp only [hCoeffs,extended_eval]
    refine (extend_sum (fun i : Fin q.terms => CellCalculusRecord.project q.coefficients w.val (vecCoord i))
      q.fits r).trans ?_
    unfold CreditEval.PlaneSideSource.test
    refine Fintype.sum_equiv (finCongr links.terms_eq) _ _ (fun i => ?_)
    change CellCalculusRecord.project q.coefficients w.val (vecCoord i) * r^i.val =
      CellCalculusRecord.project q.coefficients w.val (vecCoord ((i.cast links.terms_eq).cast links.terms_eq.symm)) *
        r^(i.cast links.terms_eq).val
    have cast_eq : (i.cast links.terms_eq).cast links.terms_eq.symm = i := Fin.ext rfl
    rw [cast_eq]
    rfl
  have harm := of_decide_eq_true (links.harmonic_eq.symm.trans (bFlag _ (by simp [DatumProgram.basic])))
  have mode := of_decide_eq_true (links.mode_eq.symm.trans (bFlag _ (by simp [DatumProgram.basic])))
  have coord := of_decide_eq_true (links.coordinate_eq.symm.trans (bFlag _ (by simp [DatumProgram.basic])))
  have horizontal := of_decide_eq_true (links.horizontal_eq.symm.trans (bFlag _ (by simp [DatumProgram.basic])))
  refine ⟨(CreditEval.harmonicChecks_iff _ _ _).2 harm,source,?_⟩
  refine ⟨(CreditEval.integerEqual_iff _ _).2 mode,(CreditEval.integerEqual_iff _ _).2 coord,?_ ,
    ?_,?_,?_,?_,funext coeffSum,?_⟩
  · apply (CreditEval.integerEqual_iff _ _).2
    simp [source,horizontal]
  · simpa only [source,edges 0,constant_eval,Int.cast_zero,Matrix.cons_val_zero] using
      eqAt (boxAt q.bounds 0) (constant 0) (by simp [DatumProgram.basic]) (by simp [DatumProgram.basic])
  · have h := positive_of_witness rs w (boxAt q.bounds 1) (basic _ (by simp [DatumProgram.basic]))
    rwa [edges 1] at h
  · rw [patch_lower p w.val d,← show scalarAt (boxAt q.bounds 2) w.val = F.lo by exact edges 2]
    exact eqAt _ _ (by simp [DatumProgram.basic]) (by simp [DatumProgram.basic])
  · rw [patch_upper p w.val d,← show scalarAt (boxAt q.bounds 3) w.val = F.hi by exact edges 3]
    exact eqAt _ _ (by simp [DatumProgram.basic]) (by simp [DatumProgram.basic])
  · intro i
    exact (CreditEval.realEqual_iff _ _).2 (links.coeff_eq i)

end
end AlpogeBuckmaster.Translation.CellReductionCredit
