import Translation.TreeRowNativeDerivedSound
import Translation.TreeRowNativeDerivedProgram
import Translation.CellReductionNativePivotBasis
import Translation.TreeRowConditionsChecked
import Translation.TreeRowNativeRead

namespace AlpogeBuckmaster.Translation.TreeRowNative

open NumericalCertificates Breakdown.CertCell CellCalculus Assembly
open Breakdown.CellCert.CellFormula (CellLayout)
open Breakdown.CellCert.CellAnalysis (IsCellBox)
open TreeCandidate.Program
open CellCalculusRecord (FiniteLayout NativeVar NativePivotBases)
open CellReductionPivot (metadata)
open private layout_eq from Translation.TreeRowNative
open private metadata_eq from Translation.CellReductionNativePivot
open private datumOrder derivedMaps from Translation.TreeRowNativeDerivedProgram
noncomputable section
set_option quotPrecheck false
attribute [local irreducible] CellCalculusRecord.Layout.rowData

variable {shift : RowShift.Layout n} {P : TensorTy} {l : FiniteLayout P shift k}
  {p : TreeCandidate.Static.Plan l}

variable (z : Plan p) (tree : Values P p.Data) (inputs : Sources z P)
  (basis : NativePivotBases P shift)

variable (w : Tensor P) (D : CellLayerData k C e m) (same : l.toLayout.mesh w = D.mesh)
    (keys : p.KeyValues) (J : Fin D.mesh.count) (b : PaperVar l w D same J)

local notation "T₀" => TreeCandidate.Packed.tables (p.realize w D same keys)
  (p.codes w D same keys) (read tree w)
local notation "W" => TreeRowConditions.decodeRows _ T₀ (z.decode w D same inputs w keys T₀)
local notation "idx" => nativeCell l w D same J
local notation "a₀" => datumEquiv l w D same J b
local notation "L" => ((l.decodeWithPins w D same).layouts J).layout b.1.1

private theorem pressureDatum_transport (M N : CellLayout) (h : M = N)
    (x : M.Datum) :
    isPressureDatum N (cast (congrArg CellLayout.Datum h) x) = isPressureDatum M x := by
  subst N
  rfl

private theorem pressureDatum_metadata (M : CellLayout) (x : M.Datum) :
    isPressureDatum (metadata M) x = isPressureDatum M x := by
  rcases x with x | x | x | x | x | x | x | x <;> rfl

set_option maxHeartbeats 1400000 in
private theorem paperDatum_pressure (x : (L).Datum) :
    isPressureDatum (CellCalculusLayout.layout shift (fun _ => 0) idx a₀.1.1)
      (paperDatumEquiv l w D same J b x) = isPressureDatum (L) x := by
  let actual := CellCalculusLayout.layout shift (l.toLayout.rowData w) idx b.1.1
  let static (ι : ℤ × ℤ) := CellCalculusLayout.layout shift (fun _ => 0) idx ι
  have label : a₀.1.1 = b.1.1 := datum_label l w D same J b
  have eq : (L) = actual := layout_eq l w D same J b.1.1
  let x' := cast (congrArg CellLayout.Datum eq) x
  let label₀ : (shift.mesh.cells idx).resolved := ⟨b.1.1, label ▸ a₀.1.2⟩
  have sameMeta : metadata actual = metadata (static a₀.1.1) :=
    (metadata_eq shift (l.toLayout.rowData w) (fun _ => 0) idx label₀).trans
      (congrArg (metadata ∘ static) label.symm)
  have readX : paperDatumEquiv l w D same J b x =
      cast (congrArg CellLayout.Datum sameMeta) x' := by
    change cast _ x = _
    let toActual := congrArg CellLayout.Datum eq
    let toStatic := congrArg CellLayout.Datum sameMeta
    exact (cast_cast toActual toStatic x).symm
  let target := static a₀.1.1
  let y := cast (congrArg CellLayout.Datum sameMeta) x'
  calc
    _ = isPressureDatum target y := congrArg (isPressureDatum target) readX
    _ = isPressureDatum (metadata target) y := (pressureDatum_metadata target y).symm
    _ = isPressureDatum (metadata actual) x' := pressureDatum_transport _ _ sameMeta x'
    _ = isPressureDatum actual x' := pressureDatum_metadata actual x'
    _ = _ := pressureDatum_transport _ _ eq x

set_option maxRecDepth 2000 in
set_option maxHeartbeats 2200000 in
/-- Replay the derived branch against the actual relation row and packed embedding. -/
theorem Plan.derivedChecks_of_passes {r : ℕ}
    (order : NativeRel shift idx a₀ ≃ Fin r) (used : Finset (NativeRel shift idx a₀))
    (tag : z.reason idx a₀ = .derived r order used)
    (axis : ((l.toLayout.mesh w).box idx).r₁ = 0 ↔ (shift.mesh.cells idx).axis = true)
    (box : IsCellBox ((l.toLayout.mesh w).box idx))
    (basisPass : IncludedAt w (l.toLayout.pivotBasisCertificate basis).premise
      (l.toLayout.pivotBasisCertificate basis).conclusion)
    (pass : ∀ r ∈ z.derivedRegions tree inputs basis order used tag, ∀ ε > 0,
      r.Mem w (tests (fun _ => 0) ε)) :
    TreeRowConditions.ReasonChecks W J b (L).relationRow ((W).reason J b) := by
  classical
  let A := derivedMaps z tree inputs basis order used tag
  let E := relationEquiv l w D same J b
  let B := paperDatumEquiv l w D same J b
  let C := datumOrder a₀
  let weight ρ := read (Code.derivedWeight (inputs idx a₀) tag) w (vecCoord (order (E.symm ρ)))
  have reason : (W).reason J b = .derived (used.map E.toEmbedding) weight :=
    z.derivedReason w inputs w D same keys T₀ J b r order used tag
  rw [reason]
  apply TreeRowConditions.ReasonChecks.derived
  have pivotEq : B b.2 = a₀.2 := by
    have eq := datumEquiv_sameLabel l w D same J b b.2
    change a₀ = ⟨a₀.1,B b.2⟩ at eq
    exact (eq_of_heq (Sigma.mk.inj_iff.mp eq).2).symm
  refine A.derivedChecks_of_mem (D := l.withCharges w D same) (R := l.decodeWithPins w D same)
    (T := TreeCandidate.decode _ T₀) (K := J) (p := p)
    b tree w W (E.symm.trans order) (B.trans C) (Equiv.refl (Fin p.slaved))
    (L).relationRow (used.map E.toEmbedding) weight ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro ρ
    change decide (order (E.symm ρ) ∈ used.map order.toEmbedding) = true ↔
      ρ ∈ used.map E.toEmbedding
    rw [decide_eq_true_eq, Finset.mem_map, Finset.mem_map]
    constructor
    · rintro ⟨x,hx,eq⟩
      change order x = order (E.symm ρ) at eq
      exact ⟨x,hx,(congrArg E (order.injective eq)).trans (E.apply_symm_apply ρ)⟩
    · rintro ⟨x,hx,eq⟩
      change E x = ρ at eq
      exact ⟨x,hx,congrArg order ((E.symm_apply_apply x).symm.trans (congrArg E.symm eq))⟩
  · intro ρ
    rfl
  · intro ρ x
    have matched := l.nativeRelationMatrix_paper basis w D same J b order.symm C.symm axis box
      (l.toLayout.nativeBasis_checked_of_pass basis w basisPass idx a₀.1 axis)
      (order (E.symm ρ)) (C (B x))
    simpa only [Equiv.symm_apply_apply, Equiv.apply_symm_apply, A, derivedMaps, DerivedMaps.forRow,
      Equiv.trans_apply, B, E] using matched
  · intro x j
    change read (packedRows p tree idx (fun i => ⟨a₀.1, C.symm i⟩)) w
      (pairCoord (C (B x)) j) = _
    rw [packedRows_at p tree w idx (fun i => ⟨a₀.1, C.symm i⟩) (C (B x)) j,
      Equiv.symm_apply_apply]
    rw [← datumEquiv_sameLabel l w D same J b x]
    exact (packedRow_at p tree w idx _ j).symm.trans (packedRow_paper l w D same p tree w keys _ J ⟨b.1,x⟩ j)
  · exact packedRow_paper l w D same p tree w keys _ J b
  · exact congrArg C pivotEq.symm
  · intro x blocked
    change (isPressureDatum _ (C.symm (C (B x))) ||
      (decide (C (B x) ≠ C a₀.2) &&
        !(decide (z.rank idx ⟨a₀.1,C.symm (C (B x))⟩ < z.rank idx a₀) &&
          (z.reason idx ⟨a₀.1,C.symm (C (B x))⟩).active))) = true
    rw [Equiv.symm_apply_apply]
    rcases blocked with pressure | ⟨unequal,blocked⟩
    · have hp : isPressureDatum (CellCalculusLayout.layout shift (fun _ => 0) idx a₀.1.1) (B x) = true :=
        (paperDatum_pressure (l := l) w D same J b x).trans pressure
      simp only [hp, Bool.true_or]
    · have ne : C (B x) ≠ C a₀.2 := by rwa [← pivotEq,C.injective.ne_iff,B.injective.ne_iff]
      have unavailable :
          ¬ (z.rank idx ⟨a₀.1,B x⟩ < z.rank idx a₀ ∧ (z.reason idx ⟨a₀.1,B x⟩).active = true) := by
        rw [← datumEquiv_sameLabel l w D same J b x]
        exact fun good => blocked (z.availableBefore w w inputs D same keys T₀ J b ⟨b.1,x⟩ good.1 good.2)
      have inactive :
          (decide (z.rank idx ⟨a₀.1,B x⟩ < z.rank idx a₀) &&
            (z.reason idx ⟨a₀.1,B x⟩).active) = false := by
        apply Bool.eq_false_iff.mpr
        intro h
        obtain ⟨rank,active⟩ := Bool.and_eq_true_iff.mp h
        exact unavailable ⟨of_decide_eq_true rank,active⟩
      simp [ne, inactive]
  · exact pass

end
end AlpogeBuckmaster.Translation.TreeRowNative
