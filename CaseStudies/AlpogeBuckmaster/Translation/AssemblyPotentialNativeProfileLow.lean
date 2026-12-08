import Translation.AssemblyPotentialNativeProfileLowSchedule
import Translation.AssemblyPotentialNativeProfile
import Translation.AssemblyGammaNativeLowBasis
import Translation.AssemblyGammaNativeRangeRowAlignment
import Translation.TreeRowNativeDatumData

namespace AlpogeBuckmaster.Translation.AssemblyPotential.ProfileProgram
open NumericalCertificates
open Breakdown.CertCell Assembly CellCalculus CellCalculusRecord
open Breakdown.CellCert.CellFormula (CellDatum)
open AssemblyGamma
open AssemblyRows (rowComplexAt rowRealMap)
open CellReductionCredit (constant DatumAxes layoutAxes)
open TreeCandidate.Program (Values read)
open CellCalculusRecord.FiniteLayout (basisDegree)
open private basisProduct from Translation.AssemblyGammaNativeLowBasisMap
open private nativeVelocitySlot lowVelocityColumn velocityDatum from Translation.AssemblyPotentialNativeProfileLowSchedule
open private paddedBasis_eq basisOfLayout from Translation.AssemblyGammaNativeLowBasis
open private paperNativeIndex nativePaperRow_read from Translation.AssemblyGammaNativeRangeLink
open private layout_eq from Translation.TreeRowNative
open private skeletonRow from Translation.CellCalculusRecordCore
noncomputable section
set_option quotPrecheck false
set_option hygiene false
set_option allowUnsafeReducibility true in
attribute [local reducible] CellCalculusRecord.Layout.mesh CellCalculusLayout.mesh CellMesh.decodeMesh
  FiniteLayout.withCharges FiniteLayout.decodeWithPins FiniteLayout.decode TreeRowNative.nativeCell Matrix

variable {P : TensorTy} {shift : RowShift.Layout n} {k : ℕ}

private def paperVelocitySlot {D : CellLayerData k C e m} {R : CellCalculusEntry D}
    {K : Fin D.mesh.count} (v : CellVars D R K) : Option (Label × Fin 3 × ℕ × ℕ) :=
  match v with
  | .inl (.inl ⟨tag, d⟩) =>
    (velocityDatum (DatumAxes.ofLayout ((R.layouts K).layout tag.val)) d).map (fun q => (tag.val, q))
  | _ => none

private theorem velocityDatum_of_axes {u v : DatumAxes} (eq : u = v)
    {x : u.Datum} {y : v.Datum} (h : HEq x y) :
    velocityDatum u x = velocityDatum v y := by
  subst v
  exact congrArg (velocityDatum u) (eq_of_heq h)

private theorem velocitySlot_paper (l : FiniteLayout P shift k) (w : Tensor P)
    (D : CellLayerData k C e m) (same : l.toLayout.mesh w = D.mesh) (K : Fin D.mesh.count)
    (v : CellVars (l.withCharges w D same) (l.decodeWithPins w D same) K) :
    nativeVelocitySlot l (K.cast (congrArg CellMesh.count same).symm) (l.paperRow w D same K v) =
      paperVelocitySlot v := by
  unfold nativeVelocitySlot
  rw [← nativePaperRow_eq (l := l) w D same K]
  erw [nativePaperRow_read (l := l) w D same K v]
  rcases v with ((b | port) | weight)
  · let b' := TreeRowNative.datumEquiv l w D same K b
    let L := (l.decodeWithPins w D same).layouts K |>.layout b.1.val
    let L' := CellCalculusLayout.layout shift (skeletonRow shift) (TreeRowNative.nativeCell l w D same K) b'.1.val
    have label : b'.1.val = b.1.val := TreeRowNative.datum_label l w D same K b
    have axes : DatumAxes.ofLayout L' = DatumAxes.ofLayout L := by
      unfold L' L
      rw [label, layout_eq l w D same K b.1.val]
      exact layoutAxes shift _ _ _ _
    have vel := velocityDatum_of_axes axes (TreeRowNative.datum_data_heq l w D same K b)
    change (velocityDatum (DatumAxes.ofLayout L') b'.2).map (fun q => (b'.1.val, q)) =
      (velocityDatum (DatumAxes.ofLayout L) b.2).map (fun q => (b.1.val, q))
    rw [vel, label]
  · rfl
  · rfl

private theorem lowVelPoly_repr {D : CellLayerData k C e m} {R : CellCalculusEntry D}
    (K : Fin D.mesh.count) (ι : D.mesh.resolved K) (a : Fin 3) (v : CellVars D R K) :
    lowVelPoly K ι a v =
      match paperVelocitySlot v with
      | none => 0
      | some (label, slot, j, t) =>
        if label = ι.val ∧ slot = a then fromBasis (((R).layouts K).layout ι.val).bases j t else 0 := by
  classical
  rcases v with ((⟨tag, q | q | q⟩ | port) | weight)
  · by_cases h : tag = ι
    · subst tag
      simp [lowVelPoly, CellDatum.lowVelocity, paperVelocitySlot, velocityDatum]
    · simp [lowVelPoly, CellDatum.lowVelocity, paperVelocitySlot, velocityDatum, h]
  · by_cases h : tag = ι
    · subst tag
      rcases q with ⟨mode,a',j,t⟩
      by_cases slot : a' = a
      · subst a'
        simp [lowVelPoly, CellDatum.lowVelocity, paperVelocitySlot, velocityDatum, ite_and, Finset.sum_ite_irrel]
      · simp [lowVelPoly, CellDatum.lowVelocity, paperVelocitySlot, velocityDatum, slot]
    · have neq : tag.val ≠ ι.val := fun h' => h (Subtype.ext h')
      simp [lowVelPoly, CellDatum.lowVelocity, paperVelocitySlot, velocityDatum, h, neq]
  · by_cases h : tag = ι
    · subst tag
      simp [lowVelPoly, CellDatum.lowVelocity, paperVelocitySlot, velocityDatum]
    · simp [lowVelPoly, CellDatum.lowVelocity, paperVelocitySlot, velocityDatum, h]
  · simp [lowVelPoly, CellDatum.lowVelocity, paperVelocitySlot, velocityDatum]
  · simp [lowVelPoly, CellDatum.lowVelocity, paperVelocitySlot, velocityDatum]

section Eval
variable (l : FiniteLayout P shift k) (w : Tensor P)
    (D : CellLayerData k C e m) (same : l.toLayout.mesh w = D.mesh) (K : Fin D.mesh.count)
local notation "J" => K.cast (congrArg CellMesh.count same).symm
local notation "rec₀" => l.decodeWithPins w D same
local notation "Q" => l.withCharges w D same
local notation "d" => basisDegree shift J

private theorem lowVelocityColumn_poly
    (ι : D.mesh.resolved K) (a : Fin 3) (v : CellVars Q rec₀ K) (radial height : Basis P d)
    (basisMatch : (⟨read radial w, read height w⟩ : EnergyLeaf.BasisTables (d+1)).Matches ((rec₀).layouts K).bases) :
    physical (fun i j => read (lowVelocityColumn l J ι.val a (l.paperRow w D same K v) radial height)
      w (pairCoord i j)) = lowVelPoly (D := Q) (R := rec₀) K ι a v := by
  let B := ((rec₀).layouts K).bases
  let x := l.paperRow w D same K v
  let f := lowVelocityColumn l J ι.val a x radial height
  have atCoef (i j : Fin (d+1)) :
      read f w (pairCoord i j) =
        match paperVelocitySlot v with
        | none => 0
        | some (label, slot, u, t) =>
          if u < d+1 ∧ t < d+1 ∧ label = ι.val ∧ slot = a ∧ i.val ≤ u ∧ j.val ≤ t then
            (B.radialCoef u i.val * B.heightCoef t j.val : ℝ) else 0 := by
    unfold f lowVelocityColumn
    rw [NativeTensor.tabulate_eval]
    change rowComplexAt (match nativeVelocitySlot l J x with
      | none => rowRealMap (constant 0)
      | some (label, slot, u, t) =>
        if hu : u < d+1 then
          if ht : t < d+1 then
            if label = ι.val ∧ slot = a ∧ i.val ≤ u ∧ j.val ≤ t then
              basisProduct radial height ⟨u,hu⟩ ⟨t,ht⟩ i j
            else rowRealMap (constant 0)
          else rowRealMap (constant 0)
        else rowRealMap (constant 0)) w = _
    rw [velocitySlot_paper l w D same K v]
    cases em : paperVelocitySlot v with
    | none => simp [CellReductionCredit.constant_eval]
    | some val =>
      rcases val with ⟨label,slot,u,t⟩
      dsimp only
      by_cases hu : u < d+1 <;> by_cases ht : t < d+1 <;>
        simp only [hu,ht,true_and,false_and,ite_false,dite_true,dite_false,
          AssemblyRows.rowRealMap_eval, CellReductionCredit.constant_eval, Int.cast_zero, Complex.ofReal_zero]
      by_cases hit : label = ι.val ∧ slot = a ∧ i.val ≤ u ∧ j.val ≤ t
      · rw [ite_eq_left hit, ite_eq_left hit]
        simp only [basisProduct, AssemblyRows.rowRealMap_eval, CellReductionPivot.binary_eval,
          CellReductionPivot.Arithmetic.scalar, CellReductionPivot.entry_eval]
        change ((read radial w (pairCoord (⟨u,hu⟩ : Fin (d+1)) i) *
          read height w (pairCoord (⟨t,ht⟩ : Fin (d+1)) j) : ℝ) : ℂ) = _
        have rr : read radial w (pairCoord (⟨u,hu⟩ : Fin (d+1)) i) = B.radialCoef u i.val :=
          basisMatch.radial ⟨u,hu⟩ i hit.2.2.1
        have zz : read height w (pairCoord (⟨t,ht⟩ : Fin (d+1)) j) = B.heightCoef t j.val :=
          basisMatch.height ⟨t,ht⟩ j hit.2.2.2
        exact congrArg (fun a : ℝ => (a : ℂ)) (congrArg₂ (· * ·) rr zz)
      · simp [hit, CellReductionCredit.constant_eval]
  rw [lowVelPoly_repr]
  change physical (fun i j : Fin (d+1) => read f w (pairCoord i j)) = _
  simp_rw [atCoef]
  cases hv : paperVelocitySlot v with
  | none => simp [physical]
  | some val =>
    rcases val with ⟨label,slot,j,t⟩
    change physical (fun u v : Fin (d+1) =>
      if j < d+1 ∧ t < d+1 ∧ label = ι.val ∧ slot = a ∧ u.val ≤ j ∧ v.val ≤ t then
        (B.radialCoef j u.val * B.heightCoef t v.val : ℝ) else 0) =
      if label = ι.val ∧ slot = a then fromBasis ((rec₀).layouts K |>.layout ι.val).bases j t else 0
    by_cases hit : label = ι.val ∧ slot = a
    · have degrees : j < d+1 ∧ t < d+1 := by
        rcases v with ((⟨tag, q | q | q⟩ | port) | weight)
        · simp [paperVelocitySlot, velocityDatum] at hv
        · rcases q with ⟨mode,a',ja,ta⟩
          change some (tag.val,a',ja.val,ta.val) = _ at hv
          have eql := Option.some.inj hv
          have bound : ((rec₀).layouts K |>.layout tag.val).degCoef ≤ d := by
            rw [projectionDegree_eq l w D same K tag.val]
            exact Finset.le_sup (f := fun ι => ((shift.mesh.cells J).degree ι).2)
              (Eq.mp (congrArg (tag.val ∈ ·) (resolved_at_native l w D same K)) tag.property)
          have hj : ja.val = j := congrArg (fun t => t.2.2.1) eql
          have ht : ta.val = t := congrArg (fun t => t.2.2.2) eql
          rw [← hj, ← ht]
          exact ⟨ja.isLt.trans (Nat.lt_succ_of_le bound), ta.isLt.trans (Nat.lt_succ_of_le bound)⟩
        · simp [paperVelocitySlot, velocityDatum] at hv
        · simp [paperVelocitySlot, velocityDatum] at hv
        · simp [paperVelocitySlot, velocityDatum] at hv
      rw [ite_eq_left hit, basisOfLayout l w D same]
      simp only [hit.1,hit.2,degrees.1,degrees.2,true_and]
      exact paddedBasis_eq B ⟨j,degrees.1⟩ ⟨t,degrees.2⟩
    · rw [ite_eq_right hit]
      have zeroCoefs (u v : Fin (d+1)) :
          (if j < d+1 ∧ t < d+1 ∧ label = ι.val ∧ slot = a ∧ u.val ≤ j ∧ v.val ≤ t then
            ((B.radialCoef j u.val * B.heightCoef t v.val : ℝ) : ℂ) else 0) = 0 :=
        ite_eq_right (fun h => hit ⟨h.2.2.1,h.2.2.2.1⟩)
      simp only [zeroCoefs,physical,MvPolynomial.C_0,zero_mul,Finset.sum_const_zero]

end Eval

theorem lowProfileColumn_poly (l : FiniteLayout P shift k) (w : Tensor P)
    (D : CellLayerData k C e m) (same : l.toLayout.mesh w = D.mesh) (K : Fin D.mesh.count)
    (ι : D.mesh.resolved K) (j : Fin 12)
    (v : CellVars (l.withCharges w D same) (l.decodeWithPins w D same) K)
    (radial height : Basis P (basisDegree shift (K.cast (congrArg CellMesh.count same).symm)))
    (basisMatch : (⟨read radial w,read height w⟩ : EnergyLeaf.BasisTables _).Matches
      ((l.decodeWithPins w D same).layouts K).bases) :
    physical (fun i h => read (lowProfileColumn l (K.cast (congrArg CellMesh.count same).symm)
      ι.val j (l.paperRow w D same K v) radial height) w (pairCoord i h)) =
        lowProfilePoly (D := l.withCharges w D same) (R := l.decodeWithPins w D same) K ι j v := by
  unfold lowProfileColumn lowProfilePoly
  split_ifs with h
  · simp only [NativeTensor.tabulate_eval, NativeTensor.entry_eval]
    exact lowBasisMap_poly l w D same K ι ⟨j.val,h⟩ v radial height basisMatch
  · exact lowVelocityColumn_poly l w D same K ι _ v radial height basisMatch

end
end AlpogeBuckmaster.Translation.AssemblyPotential.ProfileProgram
