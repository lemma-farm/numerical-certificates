import Translation.TreeRowNativeFluxTransport
import Translation.TreeRowConditionsFluxMetadata
import Translation.TreeRowConditionsChecked

namespace AlpogeBuckmaster.Translation.TreeRowNative

open NumericalCertificates RealNode ComplexNode EnergyLeaf Breakdown.CertCell CellCalculus Assembly TreeRowReason
open Breakdown.CellCert.CellFormula Breakdown.CellCert.CellAnalysis
open Breakdown.CellCert.CellCoordinates (keyOf)
open TreeCandidate.Program CellReductionCredit
open CellCalculusRecord (FiniteLayout)
open private radialFlux axialFlux streamDifference from Translation.TreeRowConditionsFlux
open private component from Translation.TreeRowNativeFluxAddress
noncomputable section

variable {shift : RowShift.Layout n} {l : FiniteLayout Q shift k} {p : TreeCandidate.Static.Plan l}
variable (z : Plan p) (cell : Values P Q) (tree : Values P p.Data) (m : Sources z P)
variable (v : Tensor P) (D : CellLayerData k C e mE) (same : l.toLayout.mesh (read cell v) = D.mesh)
variable (keys : p.KeyValues) (d : TreeCandidate.Tables (p.realize (read cell v) D same keys))
variable (K : Fin D.mesh.count) (b : PaperVar l (read cell v) D same K)

local notation "R" => l.decodeWithPins (read cell v) D same
local notation "W" => TreeRowConditions.decodeRows _ d (z.decode (read cell v) D same m v keys d)
local notation "idx" => nativeCell l (read cell v) D same K
local notation "a₀" => datumEquiv l (read cell v) D same K b

/-- The selected finite vector check uses the original packed tree row and exact face coefficients. -/
def FluxAddress.rowRegion {i : Fin n} {a : CellCalculusRecord.NativeVar shift i}
    (f : FluxAddress shift i a) (cell : Values P Q) (tree : Values P p.Data)
    (basis : Values P (BasisCoefficients 1)) (conj : Bool) (ends : Fin 2 → Parts p.slaved) :
    Region P (Tests p.width) :=
  let face := faceOn (l := l) cell i f.tag
  let expected := if f.radial then radialFluxRow face basis conj ends
    else axialFluxRow (packedVector p tree i f.first) basis conj ends
  compareRow (packedRow p tree i a) expected

set_option maxHeartbeats 850000 in
theorem fluxChecks_of_passes (f : FluxAddress shift idx a₀) (basis : Values P (BasisCoefficients 1))
    (conj : Bool) (ends : Fin 2 → Parts p.slaved)
    (valid : IsCellMesh (l.toLayout.mesh (read cell v)))
    (coord : (f.check (width := p.width)).Mem v (tests (fun _ => 0) 1))
    (gram : ∀ r ∈ faceBasisRegions (width := p.width) (faceOn (l := l) cell idx f.tag) basis,
      ∀ ε > 0, r.Mem v (tests (fun _ => 0) ε))
    (denom : (fluxDenominatorRegion (width := p.width) f.radial
      (faceOn (l := l) cell idx f.tag) basis).Mem v (tests (fun _ => 0) 1))
    (avail : f.radial = false →
      (z.availabilityRegion tree idx a₀ (fun _ : Fin 1 => f.first)).Mem v (tests (fun _ => 0) 1))
    (row : ∀ ε > 0, (f.rowRegion cell tree basis conj ends).Mem v (tests (fun _ => 0) ε))
    (readRow : ∀ x : PaperVar l (read cell v) D same K, ∀ j : Fin p.slaved,
      (W).rowVec K x j = read (packedRow p tree idx (datumEquiv l (read cell v) D same K x)) v
        (pairCoord (0 : Fin 1) j))
    (parts : ∀ i : Fin 2,
      let key := keyOf ((((R).layouts K).layout b.1.1)) b.2
      let E := (if conj then EvaluationChoice.conjugate else .direct).decode b.1.1 key
      let F := readFace (l := l) cell v idx f.tag
      PartAtKey (p.realize (read cell v) D same keys) d E.label (.stream (streamEnds F i)) false (ends i).1 ∧
      PartAtKey (p.realize (read cell v) D same keys) d E.label (.stream (streamEnds F i)) true (ends i).2) :
    let key := keyOf (((R).layouts K).layout b.1.1) b.2
    let choice := (if conj then EvaluationChoice.conjugate else .direct)
    TreeRowConditions.FluxChecks W K b
      ⟨choice.decode b.1.1 key, fun i => (ends i).1, fun i => (ends i).2⟩ := by
  intro key choice
  let S := readFace (l := l) cell v idx f.tag
  let face := faceOn (l := l) cell idx f.tag
  let u := f.paperMode (read cell v) D same K b
  let j := f.paperSide (read cell v) D same K b
  let w : FluxChoice (TreeCandidate.decode _ d) := ⟨choice.decode b.1.1 key, (fun i => (ends i).1), (fun i => (ends i).2)⟩
  change TreeRowConditions.FluxChecks W K b w
  obtain ⟨zero, shape⟩ := f.correct_of_mem v coord
  have mode : (u : ℤ) = 0 := (f.paperMode_val (read cell v) D same K b).trans zero
  have fS : (((R).layouts K).layout b.1.1).segment j = S := f.paperFace (read cell v) D same K b
  have radial : ((((R).layouts K).layout b.1.1).segment j).radial = f.radial :=
    f.radial_eq (read cell v) D same K b
  have datum := f.paperDatum (read cell v) D same K b shape
  have Sorder : S.lo < S.hi :=
    (CellCalculusLayout.face_valid (valid.box_valid idx) CellCalculusLayout.intervalCoef_leading f.tag).lo_lt_hi
  have canonical : S.testCoef = CellCalculusLayout.intervalCoef S.lo S.hi := rfl
  have lo : scalarAt (boxAt face 2) v = S.lo := faceOn_scalar cell v idx f.tag 2
  have hi : scalarAt (boxAt face 3) v = S.hi := faceOn_scalar cell v idx f.tag 3
  have lev : scalarAt (boxAt face 0) v = S.level := faceOn_scalar cell v idx f.tag 0
  have basisGood : CellBasis.Checked (read basis v) 0 S.lo S.hi := by
    have h := faceBasis_of_passes face basis v gram
    rwa [lo, hi] at h
  have coeff (i j : Fin 2) : read basis v (pairCoord i j) = S.testCoef i j :=
    (basisCoeff_at basis v i j scalarCoord).symm.trans (basisCoeff_physical basis v S canonical Sorder basisGood i j scalarCoord)
  have c00 : read basis v (pairCoord (0 : Fin 2) (0 : Fin 2)) = S.testCoef 0 0 := coeff 0 0
  have c10 : read basis v (pairCoord (1 : Fin 2) (0 : Fin 2)) = S.testCoef 1 0 := coeff 1 0
  have c11 : read basis v (pairCoord (1 : Fin 2) (1 : Fin 2)) = S.testCoef 1 1 := coeff 1 1
  have expected : ∀ j₀ : Fin p.slaved, (W).rowVec K b j₀ =
      read (if f.radial then radialFluxRow face basis conj ends
        else axialFluxRow (packedVector p tree idx f.first) basis conj ends) v (pairCoord (0 : Fin 1) j₀) := by
    intro j₀
    rw [readRow b j₀]
    exact compareRow_at _ _ v row j₀
  have evaluate : EvaluationChecks (if w.evaluation.conj then .conjugate else .direct) b.1.1 key w.evaluation := by
    cases conj <;> exact evaluationChecks _ _ _ trivial
  apply TreeRowConditions.fluxChecks_of_metadata W K b w u j mode evaluate
  · intro i
    rw [fS]
    exact parts i
  · cases h : f.radial
    · right
      let source : PaperVar l (read cell v) D same K :=
        ⟨b.1,CellDatum.sideVelocity u j 2 ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ _)⟩⟩
      have firstEq : datumEquiv l (read cell v) D same K source = f.first :=
        f.paperFirst (read cell v) D same K b
      have available := z.availability_of_mem tree idx a₀ (fun _ : Fin 1 => f.first) v (avail h) 0
      have before := z.availableBefore (read cell v) v m D same keys d K b source
        (by rw [firstEq]; exact available.1) (by rw [firstEq]; exact available.2)
      have ne := fluxDenominator_of_mem _ face basis v denom
      rw [h] at ne
      refine ⟨radial.trans h, by simpa [component,h] using datum, ?_, before.1,before.2,?_⟩
      · rw [fS, ← c10]
        exact ne
      · apply vectorPasses_of_equal
        funext i
        rw [expected i]
        simp only [h, Bool.false_eq_true, ite_false]
        rw [axialFluxRow_at (packedVector p tree idx f.first) basis conj ends v i,
          ← firstEq, packedVector_at p tree v idx _ i, ← readRow source i, c00, c10, c11]
        cases conj <;> simp only [axialFlux, fS, streamDifference, w, choice, source,
          Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Bool.false_eq_true, ite_false, ite_true,
          EvaluationChoice.decode] <;> rfl
    · left
      have pos := fluxDenominator_of_mem _ face basis v denom
      rw [h] at pos
      refine ⟨radial.trans h, by simpa [component,h] using datum, ?_, ?_⟩
      · rw [fS]
        simpa only [h, ite_true, lev] using pos
      · apply vectorPasses_of_equal
        funext i
        rw [expected i]
        simp only [h, ite_true]
        rw [radialFluxRow_at face basis conj ends v i, c00, lev]
        cases conj <;> simp only [radialFlux, fS, streamDifference, w, choice,
          Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Bool.false_eq_true, ite_false, ite_true,
          EvaluationChoice.decode] <;> rfl

end
end AlpogeBuckmaster.Translation.TreeRowNative
