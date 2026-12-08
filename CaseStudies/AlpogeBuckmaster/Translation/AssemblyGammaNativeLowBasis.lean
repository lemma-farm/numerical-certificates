import Translation.AssemblyGammaNativeLowBasisIndex
import Translation.AssemblyGammaNativeLowBasisMap
import Translation.AssemblyGammaNativeTensor
import Translation.AssemblyGammaNativeProjection
import Translation.CellReductionPivotArithmetic

namespace AlpogeBuckmaster.Translation.AssemblyGamma
open NumericalCertificates RealNode ComplexNode TreeCandidate.Program
open Breakdown.CertCell CellCalculus Assembly CellCalculusRecord
open Breakdown.CellCert.CellAnalysis Breakdown.CellCert.CellFormula
open AssemblyCellBlocks AssemblyCellBlocks.Packed AssemblyElimination Matrix
open AssemblyRows (rowRealMap rowMulMap rowComplexAt)
open CellReductionCredit (constant scalarAt)
open CellReductionPivot (binary entry)
open CellCalculusRecord.FiniteLayout (basisDegree)
open private strainIndex basisProduct from Translation.AssemblyGammaNativeLowBasisMap
open private paperStrainIndex strainIndex_paper lowGradPoly_repr from Translation.AssemblyGammaNativeLowBasisIndex
noncomputable section
set_option maxRecDepth 2600
set_option maxHeartbeats 1000000
set_option hygiene false
set_option quotPrecheck false

variable {P : TensorTy} {shift : RowShift.Layout n} {k : ℕ}

private theorem takeSum {A : Type} [AddCommMonoid A] (h : d ≤ e) (F : ℕ → A) :
    (∑ i : Fin (e+1), if i.val < d+1 then F i.val else 0) = ∑ j : Fin (d+1), F j.val := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < d+1 then F i else 0), Fin.sum_univ_eq_sum_range F]
  rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ h))]
  · exact Finset.sum_congr rfl fun i hi => ite_eq_left (Finset.mem_range.mp hi)
  · intro i _ hi
    exact ite_eq_right (fun h => hi (Finset.mem_range.mpr h))

private theorem paddedBasis_eq (B : CellBases) (j t : Fin (degree+1)) :
    physical (fun a b : Fin (degree+1) =>
      if a ≤ j ∧ b ≤ t then (B.radialCoef j.val a.val * B.heightCoef t.val b.val : ℝ) else 0) =
    fromBasis B j.val t.val := by
  classical
  unfold physical fromBasis
  simp only [apply_ite, map_zero, ite_mul, zero_mul, ite_and]
  have inner (a : Fin (degree+1)) :
      (∑ b : Fin (degree+1), if b ≤ t then
        MvPolynomial.C ((B.radialCoef j.val a.val * B.heightCoef t.val b.val : ℝ) : ℂ) * monomial a.val b.val
        else 0) =
      ∑ b ∈ Finset.range (t.val+1),
        MvPolynomial.C ((B.radialCoef j.val a.val * B.heightCoef t.val b : ℝ) : ℂ) * monomial a.val b := by
    let F (b : ℕ) : Poly :=
      MvPolynomial.C ((B.radialCoef j.val a.val * B.heightCoef t.val b : ℝ) : ℂ) * monomial a.val b
    rw [← Fin.sum_univ_eq_sum_range F]
    change (∑ b : Fin (degree+1), if b.val ≤ t.val then F b.val else 0) = _
    simpa only [Nat.lt_succ_iff] using takeSum (Nat.le_of_lt_succ t.isLt) F
  simp_rw [Finset.sum_ite_irrel, Finset.sum_const_zero, inner]
  let F (a : ℕ) : Poly := ∑ b ∈ Finset.range (t.val+1),
    MvPolynomial.C ((B.radialCoef j.val a * B.heightCoef t.val b : ℝ) : ℂ) * monomial a b
  rw [← Fin.sum_univ_eq_sum_range F]
  change (∑ a : Fin (degree+1), if a.val ≤ j.val then F a.val else 0) = _
  simpa only [Nat.lt_succ_iff] using takeSum (Nat.le_of_lt_succ j.isLt) F

private theorem basisOfLayout (l : FiniteLayout P shift k) (w : Tensor P)
    (D : CellLayerData k C e m) (same : l.toLayout.mesh w = D.mesh) (K : Fin D.mesh.count) (ι : Label) :
    (((l.decodeWithPins w D same).layouts K).layout ι).bases =
      ((l.decodeWithPins w D same).layouts K).bases := by
  let R := l.decode w D same
  let L := l.toLayout.layouts w (K.cast (congrArg CellMesh.count same).symm)
  have h : R.layouts K = L := ((l.fields w D same).toPaper_at (l.withCharges w D same) same K).1
  change ((R.layouts K).layout ι).bases = (R.layouts K).bases
  rw [h]
  rfl

theorem lowBasisMap_poly (l : FiniteLayout P shift k) (w : Tensor P)
    (D : CellLayerData k C e m) (same : l.toLayout.mesh w = D.mesh) (K : Fin D.mesh.count)
    (ι : D.mesh.resolved K) (c : Fin 9)
    (v : CellVars (l.withCharges w D same) (l.decodeWithPins w D same) K)
    (radial height : Values P (EnergyLeaf.BasisCoefficients (basisDegree shift (K.cast (congrArg CellMesh.count same).symm))))
    («matches» : (⟨read radial w, read height w⟩ : EnergyLeaf.BasisTables _).Matches
      ((l.decodeWithPins w D same).layouts K).bases) :
    let K' : Fin n := K.cast (congrArg CellMesh.count same).symm
    polynomialColumns (read (lowBasisMap l K' ι.val radial height) w) c (l.paperRow w D same K v) =
      lowGradPoly (D := l.withCharges w D same) (R := l.decodeWithPins w D same)
        K ι (finProdFinEquiv.symm c) v := by
  intro K'
  let B := ((l.decodeWithPins w D same).layouts K).bases
  let c' : Grad := finProdFinEquiv.symm c
  let F := lowBasisMap l K' ι.val radial height
  let i := l.paperRow w D same K v
  let d := basisDegree shift K'
  have atCoef (u t : Fin (d+1)) :
      read F w (PlaneJoins.coeffCoord c i u t) =
      match paperStrainIndex v with
      | none => 0
      | some (label,comp,j,z) =>
        if j < d+1 ∧ z < d+1 ∧ label = ι.val ∧ comp = c' ∧ u.val ≤ j ∧ t.val ≤ z then
          (B.radialCoef j u.val * B.heightCoef z t.val : ℝ) else 0 := by
    unfold F lowBasisMap
    rw [NativeTensor.tabulate_eval]
    change rowComplexAt (match strainIndex l K' i with
      | none => rowRealMap (constant 0)
      | some (label, comp, j, z) =>
        if hr : j < d+1 then
          if hz : z < d+1 then
            if label = ι.val ∧ comp = c' ∧ u.val ≤ j ∧ t.val ≤ z then
              basisProduct radial height ⟨j,hr⟩ ⟨z,hz⟩ u t
            else rowRealMap (constant 0)
          else rowRealMap (constant 0)
        else rowRealMap (constant 0)) w = _
    erw [strainIndex_paper l w D same K v]
    cases em : paperStrainIndex v with
    | none => simp [CellReductionCredit.constant_eval]
    | some val =>
      rcases val with ⟨label,comp,j,z⟩
      dsimp only
      by_cases hr : j < d+1 <;> by_cases hz : z < d+1 <;>
        simp only [hr,hz,true_and,false_and,ite_false,dite_true,dite_false,
          AssemblyRows.rowRealMap_eval, CellReductionCredit.constant_eval, Int.cast_zero, Complex.ofReal_zero]
      by_cases test : label = ι.val ∧ comp = c' ∧ u.val ≤ j ∧ t.val ≤ z
      · rw [ite_eq_left test, ite_eq_left test]
        simp only [basisProduct, AssemblyRows.rowRealMap_eval, CellReductionPivot.binary_eval,
          CellReductionPivot.Arithmetic.scalar, CellReductionPivot.entry_eval]
        have Er : read radial w (pairCoord (⟨j,hr⟩ : Fin (d+1)) u) = B.radialCoef j u.val :=
          «matches».radial ⟨j,hr⟩ u test.2.2.1
        have Ez : read height w (pairCoord (⟨z,hz⟩ : Fin (d+1)) t) = B.heightCoef z t.val :=
          «matches».height ⟨z,hz⟩ t test.2.2.2
        change ((read radial w (pairCoord (⟨j,hr⟩ : Fin (d+1)) u) *
          read height w (pairCoord (⟨z,hz⟩ : Fin (d+1)) t) : ℝ) : ℂ) = _
        rw [Er,Ez]
      · simp [test, CellReductionCredit.constant_eval]
  erw [lowGradPoly_repr (D := l.withCharges w D same) (R := l.decodeWithPins w D same)
    K ι (finProdFinEquiv.symm c) v]
  change physical (fun a b : Fin (d+1) => read F w (PlaneJoins.coeffCoord c i a b)) = _
  simp_rw [atCoef]
  cases hv : paperStrainIndex v with
  | none => simp [physical]
  | some value =>
    rcases value with ⟨label,comp,j,t⟩
    change physical (fun u v : Fin (d+1) =>
      if j < d+1 ∧ t < d+1 ∧ label = ι.val ∧ comp = c' ∧ u.val ≤ j ∧ v.val ≤ t then
        (B.radialCoef j u.val * B.heightCoef t v.val : ℝ) else 0) =
      if label = ι.val ∧ comp = c' then fromBasis (((l.decodeWithPins w D same).layouts K).layout ι.val).bases j t else 0
    by_cases use : label = ι.val ∧ comp = c'
    · rw [ite_eq_left use, basisOfLayout l w D same]
      have degrees : j < d+1 ∧ t < d+1 := by
        rcases v with ((⟨tag, q | q⟩ | port) | weight)
        · rcases q with ⟨mode,a,b,ja,ta⟩
          change some (tag.val,(a,b),ja.val,ta.val) = _ at hv
          have E := Option.some.inj hv
          have bound : ((l.decodeWithPins w D same).layouts K |>.layout tag.val).degCoef ≤ d := by
            rw [projectionDegree_eq l w D same K tag.val]
            exact Finset.le_sup (f := fun ι => ((shift.mesh.cells K').degree ι).2)
              (Eq.mp (congrArg (tag.val ∈ ·) (resolved_at_native l w D same K)) tag.property)
          have ej : ja.val = j := congrArg (fun t => t.2.2.1) E
          have et : ta.val = t := congrArg (fun t => t.2.2.2) E
          rw [← ej, ← et]
          exact ⟨ja.isLt.trans_le (Nat.succ_le_succ bound), ta.isLt.trans_le (Nat.succ_le_succ bound)⟩
        · simp [paperStrainIndex] at hv
        · simp [paperStrainIndex] at hv
        · simp [paperStrainIndex] at hv
      simp only [use.1,use.2,degrees.1,degrees.2,true_and]
      exact paddedBasis_eq B ⟨j,degrees.1⟩ ⟨t,degrees.2⟩
    · rw [ite_eq_right use]
      have zeroCoefs (u v : Fin (d+1)) :
          (if j < d+1 ∧ t < d+1 ∧ label = ι.val ∧ comp = c' ∧ u.val ≤ j ∧ v.val ≤ t then
            ((B.radialCoef j u.val * B.heightCoef t v.val : ℝ) : ℂ) else 0) = 0 :=
        ite_eq_right (fun h => use ⟨h.2.2.1,h.2.2.2.1⟩)
      simp only [zeroCoefs,physical,MvPolynomial.C_0,zero_mul,Finset.sum_const_zero]

end
end AlpogeBuckmaster.Translation.AssemblyGamma
