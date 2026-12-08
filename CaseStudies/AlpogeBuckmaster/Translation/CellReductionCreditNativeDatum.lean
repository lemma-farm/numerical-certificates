import Translation.CellReductionCreditDatum
import Translation.CellBasis

namespace AlpogeBuckmaster.Translation.CellReductionCredit
open NumericalCertificates RealNode EnergyLeaf Polynomial Breakdown.CertCell
open Breakdown.CellCert.CellAnalysis Breakdown.CellCert.CellFormula
open CellCalculusRecord (PatchLayout project projection_tuple)
open TensorMap (pipeMaps_eval pairMaps_eval)
noncomputable section

private abbrev Bounds := [R0,R0,R0,R0]

def faceBounds (e : Fin 4) : TensorMap Bounds Bounds :=
  let x₀ : Slot Bounds R0 := .here
  let x₁ : Slot Bounds R0 := .next .here
  let z₀ : Slot Bounds R0 := .next (.next .here)
  let z₁ : Slot Bounds R0 := .next (.next (.next .here))
  if e = 0 then .ret (.cons x₀ (.cons x₁ (.cons z₀ (.cons z₁ .nil))))
  else if e = 1 then .ret (.cons x₁ (.cons x₀ (.cons z₀ (.cons z₁ .nil))))
  else if e = 2 then .ret (.cons z₀ (.cons z₁ (.cons x₀ (.cons x₁ .nil))))
  else .ret (.cons z₁ (.cons z₀ (.cons x₀ (.cons x₁ .nil))))

def wallTuple (B : CellBox) : Tuple Tensor Bounds :=
  .cons (fun _ => B.r₁) (.cons (fun _ => B.r₂) (.cons (fun _ => B.z₁) (.cons (fun _ => B.z₂) .nil)))

def faceTuple (S : FaceSegment) : Tuple Tensor Bounds :=
  .cons (fun _ => S.level) (.cons (fun _ => S.other) (.cons (fun _ => S.lo) (.cons (fun _ => S.hi) .nil)))

theorem faceBounds_eval (t : ℝ → ℝ → ℕ → ℕ → ℝ) (B : CellBox) (e : Fin 4) :
    (faceBounds e).eval (wallTuple B) = faceTuple (CellCalculusLayout.face B t e) := by
  fin_cases e <;>
    simp [faceBounds, wallTuple, faceTuple, CellCalculusLayout.face, TensorMap.eval] <;>
    congr 2

private def selectedRow (j : Fin (q+1)) : TensorMap [BasisCoefficients q] [Vec (j.val+1)] :=
  tensorMap [A] =>
    letTensor v : Vec (j.val+1) := ∑ᵀ (e) over [A[a,e] as x] => δ[a,.integer j.val] * x;
    yieldTensors [v]

private theorem selectedRow_eval (j : Fin (q+1)) (A : Tensor (BasisCoefficients q))
    (i : Fin (j.val+1)) :
    ((selectedRow j).eval (.cons A .nil)).get .here (vecCoord i) =
      A (pairCoord j (i.castLE j.isLt)) := by
  let e : Fin (q+1) := i.castLE j.isLt
  change (∑ u : Coord [q+1,q+1], gate (u 0) j * A u * gate e (u 1)) = _
  exact sum_delta_matrix A j e

/-- A side choice carries the full finite unweighted basis table. The
selected row has the degree of the datum chosen by the layout. -/
structure NativeDatum (P : TensorTy) (p : PatchLayout P) where
  tag : Fin 4
  degree : ℕ
  row : Fin (degree+1)
  fits : row.val+1 ≤ p.dr+4
  basis : TensorMap [P] [BasisCoefficients degree]
  harmonic : Bool
  mode : Bool
  coordinate : Bool

def NativeDatum.bounds (a : NativeDatum P p) (walls : TensorMap [P] Bounds) :
    TensorMap [P] Bounds :=
  walls.pipeMaps (faceBounds a.tag)

def NativeDatum.datum (a : NativeDatum P p) (walls : TensorMap [P] Bounds) : DatumProgram P p where
  terms := a.row.val+1
  fits := a.fits
  harmonic := a.harmonic
  mode := a.mode
  coordinate := a.coordinate
  horizontal := decide (¬ a.tag.val < 2)
  bounds := a.bounds walls
  coefficients := a.basis.pipeMaps (selectedRow a.row)

private def datumInputs (a : NativeDatum P p) (walls : TensorMap [P] Bounds) :
    TensorMap [P,R0] (CellBasis.Args a.degree) :=
  let data : TensorMap [P,R0] [P] := .ret (.cons .here .nil)
  let ε : TensorMap [P,R0] [R0] := .ret (.cons (.next .here) .nil)
  let f := a.bounds walls
  ((data.pipeMaps a.basis).pairMaps
    ((data.pipeMaps (boxAt f 2)).pairMaps (data.pipeMaps (boxAt f 3)))).pairMaps ε

def NativeDatum.lift (a : NativeDatum P p) (walls : TensorMap [P] Bounds)
    (r : Region (BasisCoefficients a.degree) [R0,R0,R0]) : Region P [R0] :=
  ⟨r.shapes,(datumInputs a walls).pipeMaps r.residuals⟩

def NativeDatum.basisChecks (a : NativeDatum P p) (walls : TensorMap [P] Bounds) : List (Region P [R0]) :=
  (CellBasis.checks a.degree 0).map (a.lift walls)

private theorem lift_mem (a : NativeDatum P p) (walls : TensorMap [P] Bounds)
    (r : Region (BasisCoefficients a.degree) [R0,R0,R0]) (w : Tensor P) (ε : ℝ) :
    (a.lift walls r).Mem w (.cons (fun _ => ε) .nil) ↔
      r.Mem (project a.basis w)
        (CellBasis.samples (scalarAt (boxAt (a.bounds walls) 2) w)
          (scalarAt (boxAt (a.bounds walls) 3) w) ε) := by
  unfold NativeDatum.lift Region.Mem datumInputs CellBasis.samples
  simp only [pipeMaps_eval, pairMaps_eval, TensorMap.eval, selectTensors, Tuple.get]
  rw [projection_tuple a.basis w, scalarAt_eval (boxAt (a.bounds walls) 2) w,
    scalarAt_eval (boxAt (a.bounds walls) 3) w]
  rfl

private theorem basis_checked (a : NativeDatum P p) (walls : TensorMap [P] Bounds)
    (rs : List (Region P [R0])) (w : (scalarCertificate rs).witness)
    (included : ∀ r ∈ a.basisChecks walls, r ∈ rs) :
    CellBasis.Checked (project a.basis w.val) 0
      (scalarAt (boxAt (a.bounds walls) 2) w.val) (scalarAt (boxAt (a.bounds walls) 3) w.val) := by
  constructor
  intro r hr ε he
  exact (lift_mem a walls r w.val ε).mp <|
    scalar_region rs w (included _ (List.mem_map.mpr ⟨r,hr,rfl⟩)) ε he

private theorem selectedCoeff (a : NativeDatum P p) (walls : TensorMap [P] Bounds)
    (w : Tensor P) (i : Fin (a.row.val+1)) :
    project (a.datum walls).coefficients w (vecCoord i) =
      project a.basis w (pairCoord a.row (i.castLE a.row.isLt)) := by
  change project (a.basis.pipeMaps (selectedRow a.row)) w (vecCoord i) = _
  unfold project
  rw [pipeMaps_eval,projection_tuple a.basis w]
  exact selectedRow_eval a.row _ i

/-- Passing the finite unweighted moment checks ties the selected
projected datum coefficients to the exact interval basis on its native face. -/
def NativeDatum.links (a : NativeDatum P p) (walls : TensorMap [P] Bounds)
    (rs : List (Region P [R0])) (w : (scalarCertificate rs).witness)
    (included : ∀ r ∈ a.basisChecks walls, r ∈ rs)
    (L : CellLayout) (x : L.Datum) (m : ℕ) (lattice : ℤ × ℤ) (id : L.Datum ↪ ℤ)
    (source : L.modes) (f : Fin L.segCount) (d : Fin (L.degSide+2))
    (row_eq : a.row.val = d.val)
    (h : a.harmonic = decide (labelHarmonic m lattice = p.label))
    (mode : a.mode = decide ((source : ℤ) = lattice.1))
    (coord : a.coordinate = decide (id x = id (CellDatum.sideVelocity source f 2 d)))
    (hf : L.segment f = CellCalculusLayout.face L.box CellCalculusLayout.intervalCoef a.tag)
    (faces : (walls.eval (.cons w.val .nil)) = wallTuple L.box)
    (box : IsCellBox L.box) :
    (a.datum walls).Links w.val L x m lattice id := by
  let S := L.segment f
  have bounds_eq : (a.bounds walls).eval (.cons w.val .nil) = faceTuple S := by
    change (a.bounds walls).eval (.cons w.val .nil) = faceTuple (L.segment f)
    rw [NativeDatum.bounds,pipeMaps_eval,faces,hf]
    exact faceBounds_eval _ _ _
  have checked := basis_checked a walls rs w included
  have low : scalarAt (boxAt (a.bounds walls) 2) w.val = S.lo := by
    unfold scalarAt boxAt
    rw [pipeMaps_eval,bounds_eq]
    rfl
  have high : scalarAt (boxAt (a.bounds walls) 3) w.val = S.hi := by
    unfold scalarAt boxAt
    rw [pipeMaps_eval,bounds_eq]
    rfl
  have pass : CellBasis.Checked (project a.basis w.val) 0 S.lo S.hi :=
    Eq.mp (congrArg₂ (CellBasis.Checked (project a.basis w.val) 0) low high) checked
  have order : S.lo < S.hi := by
    rw [show S = CellCalculusLayout.face L.box CellCalculusLayout.intervalCoef a.tag from hf]
    exact CellCalculusLayout.face_width box _
  have poly := CellBasis.rowPoly_canonical order (fun x _ => by simp) pass a.row
  rw [show (fun x : ℝ => x ^ (0 : ℕ)) = fun _ => 1 from funext fun x => pow_zero x] at poly
  refine ⟨source,f,d,congrArg (· + 1) row_eq,h,mode,coord,?_,bounds_eq,?_⟩
  · simp [NativeDatum.datum,hf,CellCalculusLayout.face]
  · intro i
    let j : Fin (a.row.val+1) := i.cast (congrArg (· + 1) row_eq).symm
    have j_lt : i.val < a.degree+1 := lt_of_lt_of_le j.isLt a.row.isLt
    change project (a.datum walls).coefficients w.val (vecCoord j) = S.testCoef d i
    refine (selectedCoeff a walls w.val j).trans ?_
    have c := congrArg (fun p : Polynomial ℝ => p.coeff i.val) poly
    simp only [CellBasis.rowPoly_coeff, dite_eq_left j_lt] at c
    have coef : S.testCoef d i = CellCalculusLayout.intervalCoef S.lo S.hi d.val i.val := by
      change (L.segment f).testCoef d i = CellCalculusLayout.intervalCoef (L.segment f).lo (L.segment f).hi d.val i.val
      rw [hf]
      rfl
    have same : CellCalculusLayout.intervalCoef S.lo S.hi a.row.val i.val =
        CellCalculusLayout.intervalCoef S.lo S.hi d.val i.val :=
      congrArg (fun n => CellCalculusLayout.intervalCoef S.lo S.hi n i.val) row_eq
    exact c.trans (same.trans coef.symm)

end
end AlpogeBuckmaster.Translation.CellReductionCredit
