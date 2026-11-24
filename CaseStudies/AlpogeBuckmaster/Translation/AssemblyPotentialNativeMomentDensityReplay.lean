import Translation.AssemblyPotentialNativeMomentCoefficientRows
import Translation.AssemblyPotentialNativeMomentDensityMatches
import Translation.AssemblyPotentialNativeDensity
import Translation.AssemblyPotentialNativeLocalSound

namespace AlpogeBuckmaster.Translation.AssemblyPotential.ProfileProgram

open NumericalCertificates RealNode ComplexNode Matrix
open Breakdown.CertCell Breakdown.CellCert.CellAnalysis Assembly CellCalculus
open AssemblyGamma AssemblyCellBlocks.Packed CellCalculusRecord
open AssemblyRows (rowRealMap rowRealMap_eval)
open CellReductionCredit (ScalarMap scalarAt constant_eval)
open CellReductionPivot (binary_eval Arithmetic)
open AssemblyRows.NativeBand (tableCoeff)
open TreeCandidate.Program (read)
open private staticMode staticTerm from Translation.AssemblyPotentialNativeMomentViews
open private radiusColumn from Translation.AssemblyPotentialNativeMomentDensityProgram
open private gradCostMap_at from Translation.AssemblyPotentialNativeLocalSound
open private gradCost from Translation.AssemblyPotentialLocal
noncomputable section
set_option maxRecDepth 2200
set_option maxHeartbeats 2100000
set_option allowUnsafeReducibility true in
attribute [local reducible] FiniteLayout.withCharges
attribute [local irreducible] columnPoly

private theorem radiusColumn_poly (radial : Bool) (w : Tensor P) :
    columnPoly (radiusColumn radial) w = if radial then MvPolynomial.X 0 else 1 := by
  have coef (a b : Fin 2) :
      tableCoeff (read (radiusColumn radial) w) a b =
        if a.val = (if radial then 1 else 0) ∧ b.val = 0 then 1 else 0 := by
    rw [tableCoeff, radiusColumn, NativeTensor.tabulate_eval, rowRealMap_eval, constant_eval]
    change (((if a.val = (if radial then 1 else 0) ∧ b.val = 0 then 1 else 0 : ℤ) : ℝ) : ℂ) = _
    cases radial <;> fin_cases a <;> fin_cases b <;> norm_num
  unfold columnPoly physical
  change (∑ a : Fin 2, ∑ b : Fin 2,
    MvPolynomial.C (tableCoeff (read (radiusColumn radial) w) a b) * monomial a.val b.val) = _
  simp only [coef, Fin.sum_univ_two]
  cases radial <;> norm_num [monomial]

private theorem polynomialSesq_entries {V I J : Type} [Fintype I] [Fintype J]
    (F : Matrix I V Poly) (M : Matrix I J Poly) (G : Matrix J V Poly) (i j : V) :
    polynomialSesq F M G i j =
      ∑ r, ∑ s, AssemblyGamma.conjugate (F r i) * M r s * G s j := by
  rw [polynomialSesq, Matrix.mul_apply, Finset.sum_comm]
  simp only [Matrix.mul_apply, polynomialAdjoint, Finset.sum_mul]

variable {shift : RowShift.Layout n} {l : FiniteLayout P shift k} {p : CellPlan n}
    {a : p.Inputs P l.rowCount k} (m : PotentialMomentLayout l a)
    (o : DensityOperands l) (b : LocalOperands P n)
    (w : Tensor P) (D : CellLayerData k U e m₀) (same : l.toLayout.mesh w = D.mesh)

local notation "D₀" => l.withCharges w D same
local notation "R₀" => l.decodeWithPins w D same
local notation "L₀" => p.axes l w D same
local notation "Q₀" => AssemblyCouplingPacked.decode (a.couplingLayout l w D same) w
local notation "idx" K => Fin.cast (Eq.symm (congrArg CellMesh.count same)) K

variable (A : AssemblyEntry (l.withCharges w D same) (l.decodeWithPins w D same))
    (scalars : b.Matches w A (AssemblyCouplingPacked.decode (a.couplingLayout l w D same) w)
      (fun K => K.cast (congrArg CellMesh.count same).symm))
    (axis : ∀ K : Fin D.mesh.count, (shift.mesh.cells (K.cast (congrArg CellMesh.count same).symm)).axis =
      decide ((D.mesh.box K).r₁ = 0))


variable (maps : o.Matches (a := a) w D same)

private theorem keptCandidate_at (K : Fin D.mesh.count) (t : KeptTerm Q₀ K)
    (i j : CellVars D₀ R₀ K) :
    columnPoly (candidateKeptColumn m (idx K) (staticTerm l a w D same K t)
        ((L₀).var K i) ((L₀).var K j)) w =
      (m.views w D same).keptPolys w K t i j := by
  unfold columnPoly MomentViews.keptPolys candidateKeptColumn
  congr 1
  funext u v
  rw [tableCoeff, NativeTensor.tabulate_eval, NativeTensor.entry_eval]
  rfl

include scalars axis maps in
private theorem densityCompiled_at (K : Fin D.mesh.count) (t : KeptTerm Q₀ K)
    (i j : CellVars D₀ R₀ K) :
    columnPoly (o.densityColumn (a := a) b (idx K) (staticTerm l a w D same K t)
        ((L₀).var K i) ((L₀).var K j)) w =
      keptColumns Q₀ (fun K ι => nativeLocalMatrixPoly l w D same K ι.val) K t i j := by
  let J : Fin n := idx K
  have hc : o.profileDegree J + o.couplingDegree J + o.profileDegree J ≤ o.coreDegree J := by
    unfold DensityOperands.coreDegree
    omega
  have hl : o.profileDegree J + o.localDegree J + o.profileDegree J ≤ o.coreDegree J := by
    unfold DensityOperands.coreDegree
    omega
  have hs : o.profileDegree J + o.profileDegree J ≤ o.coreDegree J := by
    unfold DensityOperands.coreDegree
    omega
  have weight : (if (shift.mesh.cells J).axis then MvPolynomial.X 0 else 1 : Poly) =
      lineWeight (D.mesh.box K) := by
    rw [show (shift.mesh.cells J).axis = decide ((D.mesh.box K).r₁ = 0) from axis K]
    by_cases h : (D.mesh.box K).r₁ = 0 <;> simp [lineWeight,h]
  have longValue (ι : ℤ × ℤ) :
      scalarAt (b.longFactorMap J ι) w = longFactor ((Q₀).potential K) ι := by
    unfold LocalOperands.longFactorMap longFactor
    rw [show b.potentialCut J = ((Q₀).potential K).longCut from scalars.potentialCut K]
    have factor : scalarAt (b.header J 11) w = ((Q₀).potential K).longBalance :=
      scalars.header K 11
    split <;> simp [factor, binary_eval, Arithmetic.scalar, constant_eval]
  let potential := (Q₀).potential K
  have h0 : scalarAt (b.header J 0) w = potential.length := scalars.header K 0
  have h1 : scalarAt (b.header J 1) w = potential.epsLength := scalars.header K 1
  have h2 : scalarAt (b.header J 2) w = potential.epsStrain := scalars.header K 2
  have h3 : scalarAt (b.header J 3) w = potential.epsGrad := scalars.header K 3
  have h4 : scalarAt (b.header J 4) w = potential.highStrain := scalars.header K 4
  have h5 : scalarAt (b.header J 5) w = potential.highGrad := scalars.header K 5
  have h6 : scalarAt (b.header J 6) w = potential.youngCurl := scalars.header K 6
  have h7 : scalarAt (b.header J 7) w = potential.youngStrain := scalars.header K 7
  have h8 : scalarAt (b.header J 8) w = potential.youngVel := scalars.header K 8
  have h9 : scalarAt (b.header J 9) w = potential.longStrain := scalars.header K 9
  have h10 : scalarAt (b.header J 10) w = potential.longGrad := scalars.header K 10
  have padC (f : Column P (o.profileDegree J + o.couplingDegree J + o.profileDegree J)) :
      columnPoly (padColumn f (o.coreDegree J)) w = columnPoly f w := padColumn_poly f w hc
  have padL (f : Column P (o.profileDegree J + o.localDegree J + o.profileDegree J)) :
      columnPoly (padColumn f (o.coreDegree J)) w = columnPoly f w := padColumn_poly f w hl
  have padS (f : Column P (o.profileDegree J + o.profileDegree J)) :
      columnPoly (padColumn f (o.coreDegree J)) w = columnPoly f w := padColumn_poly f w hs
  have prof (ι : D.mesh.resolved K) (j : Fin 12) (x : CellVars D₀ R₀ K) (upper : Bool) :
      columnPoly (o.profile J upper (staticMode l w D same K ι) j ((L₀).var K x)) w =
        if upper then upperProfilePoly Q₀ K ι j x else bandProfilePoly Q₀ K ι j x :=
    maps.profile K ι j x upper
  have coupling (α : ℤ × ℤ) (r s : Fin 12) :
      columnPoly (o.coupling J α r s) w = couplingPoly D₀ K α r s :=
    maps.coupling K α r s
  have localMatrix (ι : D.mesh.resolved K) (r s : Fin 12) :
      columnPoly (o.localMatrix J (staticMode l w D same K ι) r s) w =
        nativeLocalMatrixPoly l w D same K ι.val r s :=
    maps.localMatrix K ι r s
  have splitProfile (c g v : ScalarMap P) (ι : D.mesh.resolved K) (upper : Bool) :
      columnPoly (splitColumn c g v
        (fun r => o.profile J upper (staticMode l w D same K ι) r ((L₀).var K i))
        (fun r => o.profile J upper (staticMode l w D same K ι) r ((L₀).var K j))) w =
      splitColumns (scalarAt c w) (scalarAt g w) (scalarAt v w)
        (if upper then upperProfilePoly Q₀ K ι else bandProfilePoly Q₀ K ι) i j := by
    let F (r : Fin 12) (x : CellVars D₀ R₀ K) :=
      o.profile J upper (staticMode l w D same K ι) r ((L₀).var K x)
    have h (r x) : columnPoly (F r x) w =
        (if upper then upperProfilePoly Q₀ K ι else bandProfilePoly Q₀ K ι) r x := by
      cases upper <;> exact prof ι r x _
    exact (splitColumn_poly c g v F w i j).trans (congrArg
      (fun f => splitColumns (scalarAt c w) (scalarAt g w) (scalarAt v w) f i j)
      (funext fun r => funext fun x => h r x))
  change columnPoly (o.densityColumn (a := a) b J (staticTerm l a w D same K t)
    ((L₀).var K i) ((L₀).var K j)) w = _
  cases t <;> unfold DensityOperands.densityColumn <;>
    simp only [staticTerm, mulColumns_poly, radiusColumn_poly, keptColumns, polynomialScale,
      padC, padL, padS, sesqColumn_poly, splitProfile, prof, coupling, localMatrix,
      h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
      longValue, binary_eval, Arithmetic.scalar,
      constant_eval,gradCostMap_at,scaleColumn_poly,rowRealMap_eval,polynomialSesq_entries,
      weight,eq_self,Bool.false_eq_true,ite_true,ite_false] <;>
    try simp only [staticMode, gradCost, Int.cast_ofNat]
  case absorb ι =>
    have curl : scalarAt (b.leaf J ι.val 2) w = ((R₀).leaves K).curlAbsorb ι.val :=
      scalars.leaf K ι 2
    have strain : scalarAt (b.leaf J ι.val 0) w = ((R₀).leaves K).strainAbsorb ι.val :=
      scalars.leaf K ι 0
    have velocity : scalarAt (b.leaf J ι.val 1) w = ((R₀).leaves K).velocityAbsorb ι.val :=
      scalars.leaf K ι 1
    simp only [curl, strain, velocity] <;> exact mul_comm _ _
  case group g ι =>
    have strain : scalarAt (b.group J g.val 0) w = potential.groupStrain g :=
      scalars.group K g 0
    have grad : scalarAt (b.group J g.val 1) w = potential.groupGrad g :=
      scalars.group K g 1
    have kappa : scalarAt (b.group J g.val 4) w = potential.groupKappa g :=
      scalars.group K g 4
    simp only [strain, grad, kappa] <;> exact mul_comm _ _
  all_goals exact mul_comm _ _

include scalars axis maps in
/-- Checked equality of the finite coefficient tables gives the complete
density identity for every column pair. -/
theorem densityCoefficients_of_pass (pass : (densityCertificate m o b).witness)
    (parent : pass.val = w) (K : Fin D.mesh.count) (t : KeptTerm Q₀ K) (i j : CellVars D₀ R₀ K) :
    CoefficientChecks (keptColumns Q₀ (fun K ι => nativeLocalMatrixPoly l w D same K ι.val) K t i j)
      ((m.views w D same).keptPolys w K t i j) := by
  have h := densityEquality_of_pass m o b pass.val pass.property (idx K) (staticTerm l a w D same K t)
    ((L₀).var K i) ((L₀).var K j)
  rw [parent, densityCompiled_at o b w D same A scalars axis maps, keptCandidate_at] at h
  exact coefficientChecks_iff.mpr h

end
end AlpogeBuckmaster.Translation.AssemblyPotential.ProfileProgram
