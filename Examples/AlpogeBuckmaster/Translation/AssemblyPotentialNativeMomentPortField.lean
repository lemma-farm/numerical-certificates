import Translation.AssemblyPotentialNativeMomentPortFieldSchedule
import Translation.AssemblyPotentialNativeMomentDensityMatches
import Translation.AssemblyEliminationBandProjection

namespace AlpogeBuckmaster.Translation.AssemblyPotential.ProfileProgram

open NumericalCertificates RealNode ComplexNode TreeCandidate.Program
open Breakdown.CertCell CellCalculus CellCalculusRecord Assembly
open AssemblyGamma AssemblyCellBlocks AssemblyCellBlocks.Packed
open AssemblyRows (WeakMargins cellActuatorModel)
open AssemblyRows.NativeBand (tableCoeff)
open CellReduction (SharedRows)
open private pairCertificate candidatePortColumn candidateSourceColumn from Translation.AssemblyPotentialNativeMomentPortFieldSchedule
open private coeff3 from Translation.AssemblyPotentialNativeMoments
open private staticMode from Translation.AssemblyPotentialNativeMomentViews
open private sourceBasis from Translation.AssemblyPotentialSource
open private member_of_fold from Auxiliary.CellMesh
open private meshAt from Translation.CellLeafBasisCandidate

set_option allowUnsafeReducibility true in
attribute [local reducible] CellCalculusRecord.Layout.mesh CellCalculusLayout.mesh CellMesh.decodeMesh
noncomputable section
set_option quotPrecheck false
set_option hygiene false
set_option maxRecDepth 2300
set_option maxHeartbeats 1400000

variable {shift : RowShift.Layout n} {l : FiniteLayout P shift k} {p : CellPlan n}
    {a : p.Inputs P l.rowCount k} (o : DensityOperands l)

private theorem pairCertificate_poly (f : Column P d) (g : Column P e) (w : Tensor P)
    (pass : IncludedAt w (pairCertificate f g).premise (pairCertificate f g).conclusion) :
    columnPoly f w = columnPoly g w := by
  have eq := columnEquality_of_pass (padColumn f (max d e)) (padColumn g (max d e)) w
  rw [padColumn_poly _ _ (le_max_left _ _), padColumn_poly _ _ (le_max_right _ _)] at eq
  apply eq
  intro i j
  dsimp only
  intro xs hx
  exact member_of_fold _ _ _ _ (pass xs hx) _
    (List.mem_flatMap.mpr ⟨i,List.mem_finRange _,List.mem_map.mpr ⟨j,List.mem_finRange _,rfl⟩⟩)

variable (w : Tensor P) (D : CellLayerData k C e m₀) (same : l.toLayout.mesh w = D.mesh)
local notation "Q" => l.withCharges w D same
local notation "rec₀" => l.decodeWithPins w D same
local notation "L" => p.axes l w D same
local notation "pot" => AssemblyCouplingPacked.decode (a.couplingLayout l w D same) w
local notation "idx" K => (K.cast (congrArg CellMesh.count same).symm : Fin n)
variable (maps : o.Matches (a := a) w D same)

include maps in
theorem sourceColumn_poly (K : Fin D.mesh.count) (ι : ℤ × ℤ) (j : Fin 12) (x : CellVars Q rec₀ K) :
    columnPoly (o.sourceColumn (idx K) ι j ((L).var K x)) w = sourceColumnPoly pot K ι j x := by
  let modes : D.mesh.resolved K ≃ (shift.mesh.cells (idx K)).resolved := {
    toFun := staticMode l w D same K
    invFun := fun b => ⟨b.val, Eq.mp
      (congrArg (b.val ∈ ·) (resolved_at_native l w D same K).symm) b.property⟩
    left_inv := fun _ => Subtype.ext rfl
    right_inv := fun _ => Subtype.ext rfl }
  unfold DensityOperands.sourceColumn
  rw [sumColumns_poly, ← modes.sum_comp]
  simp only [sumColumns_poly, mulColumns_poly, sourceColumnPoly]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro i _
  change columnPoly (o.coupling (idx K) (ι - b.val) j i) w *
    columnPoly (o.profile (idx K) true (staticMode l w D same K b) i ((L).var K x)) w = _
  rw [maps.coupling, maps.profile]
  rfl

include maps in
private theorem portFieldColumn_poly (K : Fin D.mesh.count) (ι : D.mesh.resolved K)
    (j : Fin 12) (x : CellVars Q rec₀ K) :
    columnPoly (o.portFieldColumn (idx K) (staticMode l w D same K ι) j ((L).var K x)) w =
      nativePortColumnPoly l w D same pot K ι j x := by
  unfold DensityOperands.portFieldColumn
  unfold DensityOperands.portFieldDegree
  rw [addColumns_poly, padColumn_poly _ _ (Nat.add_le_add_right (le_max_left _ _) _),
    padColumn_poly _ _ (Nat.add_le_add_right (le_max_right _ _) _),
    sourceColumn_poly o w D same maps]
  change _ = sourceColumnPoly pot K ι.val j x + _
  congr 1
  simp [sumColumns_poly, mulColumns_poly, maps.localMatrix, maps.profile]

include maps in
theorem portFields_of_pass (m : PotentialMomentLayout l a)
    (pass : ∀ c ∈ portFieldRows o m, IncludedAt w c.2.premise c.2.conclusion) :
    ∀ K ι j x, ∀ z ∈ (D.mesh.box K).rect, WeakMargins (fun _ : Fin 1 =>
      -‖tailUnweightedForm pot K ι j z (sourceBasis (D := Q) (R := rec₀) K x) -
        atPoint z (((m.views w D same).portPolys w).field K ι j x)‖ ^ 2) := by
  apply nativePortField_of_coefficients l w D same (a.canonical l w D same)
  intro K ι j x
  let K₀ := idx K
  let b := staticMode l w D same K ι
  let y := (L).var K x
  have h := pairCertificate_poly (o.portFieldColumn K₀ b j y) (candidatePortColumn m K₀ b j y) w
    (pass _ (List.mem_flatMap.mpr ⟨K₀,List.mem_finRange _,List.mem_flatMap.mpr ⟨b,by rw [Finset.mem_toList]; exact Finset.mem_univ _,
      List.mem_flatMap.mpr ⟨j,List.mem_finRange _,List.mem_map.mpr ⟨y,List.mem_finRange _,rfl⟩⟩⟩⟩))
  rw [portFieldColumn_poly o w D same maps] at h
  apply coefficientChecks_iff.mpr
  refine h.trans ?_
  unfold candidatePortColumn columnPoly MomentViews.portPolys
  apply congrArg physical
  funext u v
  change TreeCandidate.Program.read (NativeTensor.tabulate
    (s := [m.portDegree K₀ + 1, m.portDegree K₀ + 1]) fun r =>
      NativeTensor.entry (m.port K₀ b j) (coeff3 y (r 0) (r 1))) w (pairCoord u v) = _
  rw [NativeTensor.tabulate_eval, NativeTensor.entry_eval]
  rfl

private theorem candidateSourceColumn_poly (K : Fin D.mesh.count) (ι : ℤ × ℤ)
    (j : Fin 12) (x : CellVars Q rec₀ K) :
    columnPoly (candidateSourceColumn (a := a) (idx K) ι j ((L).var K x)) w =
      storedSourcePoly L (a.blockTables l w D same) K ι j x := by
  have atBox : (l.toLayout.mesh w).box (idx K) = D.mesh.box K := (meshAt same.symm K).1.symm
  unfold candidateSourceColumn storedSourcePoly
  rw [referenceColumn_poly _ _ _ _ (l.toLayout.endpoints_eq w (idx K)), atBox]
  congr 1
  funext u v
  exact p.bandSourceView_at l w D same a K .potential ι ((L).var K x) j u v

include maps in
theorem sourceFields_of_pass
    (pass : ∀ c ∈ sourceFieldRows (a := a) o, IncludedAt w c.2.premise c.2.conclusion) :
    SourceChecks (decodeAssembly L (a.blockTables l w D same) (cellActuatorModel Q)) pot := by
  apply sourceChecks_of_coefficients _ _ _ (a.canonical l w D same)
  intro K ι x j
  let K₀ := idx K
  let b : (shift.mesh.cells K₀).band :=
    ⟨ι.val, Eq.mp (congrArg (ι.val ∈ ·) (band_at_native l w D same K)) ι.property⟩
  let y := (L).var K x
  have h := pairCertificate_poly (candidateSourceColumn (a := a) K₀ b.val j y)
    (o.sourceColumn K₀ b.val j y) w
    (pass _ (List.mem_flatMap.mpr ⟨K₀,List.mem_finRange _,List.mem_flatMap.mpr ⟨b,by rw [Finset.mem_toList]; exact Finset.mem_attach _ _,
      List.mem_flatMap.mpr ⟨j,List.mem_finRange _,List.mem_map.mpr ⟨y,List.mem_finRange _,rfl⟩⟩⟩⟩))
  apply coefficientChecks_iff.mpr
  exact (candidateSourceColumn_poly (a := a) w D same K ι.val j x).symm.trans
    (h.trans (sourceColumn_poly o w D same maps K ι.val j x))

end
end AlpogeBuckmaster.Translation.AssemblyPotential.ProfileProgram
