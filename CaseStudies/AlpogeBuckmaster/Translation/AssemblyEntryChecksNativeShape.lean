import Translation.AssemblyEntryChecksNativeReplay
import Translation.AssemblyCellBlockStatic
import Translation.AssemblyCellLayerResiduals

namespace AlpogeBuckmaster.Translation.AssemblyEntryChecksNative

open NumericalCertificates RealNode ComplexNode TreeCandidate.Program
open Breakdown.CertCell CellCalculus Assembly AssemblyRows AssemblyBlindness
open Breakdown.CellCert.CellFormula (CellLayout CellDatum)
open CellCalculusRecord (FiniteLayout NativeVar)
open AssemblyCellBlocks AssemblyCellBlocks.Packed
noncomputable section

abbrev NativeTested (s : RowShift.Layout n) (K : Fin n) :=
  Σ ι : (s.mesh.cells K).tested, Fin
    (((RowFamily.findBlock s.rows K ι.1).map fun i => (RowFamily.block s.rows i).tests).getD 0)

abbrev NativePressure (s : RowShift.Layout n) (K : Fin n) :=
  {d : NativeVar s K //
    isPressureDatum (CellCalculusLayout.layout s (fun _ => 0) K d.1.1) d.2 = true}

/-- The static dimensions used by the assembly entry certificate. -/
def nativeShape {s : RowShift.Layout n} (l : FiniteLayout P s k) (p : CellPlan n)
    (gauges : ℕ) (rank : Fin n → ℕ) (K : Fin n) : CellShape where
  rows := p.rows K
  columns := l.rowCount K
  tests := Fintype.card (NativeTested s K)
  tested := Fintype.card ((s.mesh.cells K).tested : Type)
  resolved := Fintype.card ((s.mesh.cells K).resolved : Type)
  rank := rank K
  gauges := gauges
  pressure := Fintype.card (NativePressure s K)
  modes := Fintype.card (p.modes K)
  degree := p.degree K

private theorem cellLabels_eq {M N : CellMesh} (same : M = N) (K : Fin N.count)
    (f : ∀ M : CellMesh, Fin M.count → Finset (ℤ × ℤ)) :
    f N K = f M (K.cast (congrArg CellMesh.count same).symm) := by
  subst N
  rfl

private theorem testedTypeOfLabels_eq (u v : Finset (ℤ × ℤ)) (eq : u = v)
    (c d : (ℤ × ℤ) → ℕ) (h : ∀ ι, c ι = d ι) :
    (Σ i : u, Fin (c i.1)) = (Σ i : v, Fin (d i.1)) := by
  subst v
  rw [show c = d from funext h]

theorem testedType_eq {s : RowShift.Layout n} (l : FiniteLayout P s k) (w : Tensor P)
    (D : CellLayerData k C e m) (same : l.toLayout.mesh w = D.mesh) (K : Fin D.mesh.count)
    (h : ∀ ι, D.rows.testCount K ι =
      (((RowFamily.findBlock s.rows (K.cast (congrArg CellMesh.count same).symm) ι).map
        fun i => (RowFamily.block s.rows i).tests).getD 0)) :
    TestedIndex D K = NativeTested s (K.cast (congrArg CellMesh.count same).symm) :=
  testedTypeOfLabels_eq _ _ (cellLabels_eq same K CellMesh.tested) _ _ h

private theorem tested_card {s : RowShift.Layout n} (l : FiniteLayout P s k) (w : Tensor P)
    (D : CellLayerData k C e m) (same : l.toLayout.mesh w = D.mesh) (K : Fin D.mesh.count)
    (h : ∀ ι, D.rows.testCount K ι =
      (((RowFamily.findBlock s.rows (K.cast (congrArg CellMesh.count same).symm) ι).map
        fun i => (RowFamily.block s.rows i).tests).getD 0)) :
    Fintype.card (TestedIndex D K) =
      Fintype.card (NativeTested s (K.cast (congrArg CellMesh.count same).symm)) :=
  Fintype.card_congr (Equiv.cast (testedType_eq l w D same K h))

private def pressureTag {modes : Finset ℤ} {Q q segs ps corners : ℕ} :
    CellDatum modes Q q segs ps corners → Bool
  | .inr (.inr (.inr (.inr (.inl _)))) => true
  | _ => false

private theorem pressureTag_eq (L : CellLayout) (d : L.Datum) :
    isPressureDatum L d = pressureTag d := by
  rcases d with a | a | a | a | a | a | a | a <;> rfl

private theorem pressureTypeOfLayout_eq {s : RowShift.Layout n}
    (l : FiniteLayout P s k) (w : Tensor P)
    (M : CellMesh) (same : l.toLayout.mesh w = M) (K : Fin M.count) (L : CellModeLayouts)
    (h : L = l.toLayout.layouts w (K.cast (congrArg CellMesh.count same).symm)) :
    {d : CellVar M K L // isPressureDatum (L.layout d.1.1) d.2 = true} =
      NativePressure s (K.cast (congrArg CellMesh.count same).symm) := by
  subst M
  subst L
  simp only [NativePressure, pressureTag_eq, CellVar, CellCalculusRecord.Layout.mesh,
    CellCalculusRecord.Layout.layouts, CellCalculusLayout.modeLayouts, CellLayout.Datum,
    CellCalculusLayout.layout, CellCalculusLayout.modeLayout, CellCalculusLayout.mesh,
    CellMesh.decodeMesh]
  rfl

theorem pressureType_eq {s : RowShift.Layout n} (l : FiniteLayout P s k) (w : Tensor P)
    (D : CellLayerData k C e m) (same : l.toLayout.mesh w = D.mesh) (K : Fin D.mesh.count) :
    PressureDatum (l.withCharges w D same) (l.decodeWithPins w D same) K =
      NativePressure s (K.cast (congrArg CellMesh.count same).symm) := by
  let R := l.decodeWithPins w D same
  have h : R.layouts K = l.toLayout.layouts w (K.cast (congrArg CellMesh.count same).symm) :=
    ((l.fields w D same).toPaper_at (l.withCharges w D same) same K).1
  exact pressureTypeOfLayout_eq l w D.mesh same K _ h

theorem pressure_card {s : RowShift.Layout n} (l : FiniteLayout P s k) (w : Tensor P)
    (D : CellLayerData k C e m) (same : l.toLayout.mesh w = D.mesh) (K : Fin D.mesh.count) :
    Fintype.card (PressureDatum (l.withCharges w D same) (l.decodeWithPins w D same) K) =
      Fintype.card (NativePressure s (K.cast (congrArg CellMesh.count same).symm)) :=
  Fintype.card_congr (Equiv.cast (pressureType_eq l w D same K))

/-- In the fixed certificate, pressure rows occupy their original cell
matrix addresses. -/
def nativePressureAddress {s : RowShift.Layout n} (l : FiniteLayout P s k) (K : Fin n)
    (a : Fin (Fintype.card (NativePressure s K))) : Fin (l.rowCount K) :=
  l.cellRow K (.inl (.inl ((Fintype.equivFin (NativePressure s K)).symm a).1))

theorem nativeShape_eq {s : RowShift.Layout n} (l : FiniteLayout P s k) (w : Tensor P)
    (D : CellLayerData k C e m) (same : l.toLayout.mesh w = D.mesh)
    (T : TreeEntry (l.withCharges w D same) (l.decodeWithPins w D same))
    (p : CellPlan n) (rank : Fin n → ℕ) (K : Fin D.mesh.count)
    (h : ∀ ι, D.rows.testCount K ι =
      (((RowFamily.findBlock s.rows (K.cast (congrArg CellMesh.count same).symm) ι).map
        fun i => (RowFamily.block s.rows i).tests).getD 0)) :
    let J : Fin n := K.cast (congrArg CellMesh.count same).symm
    nativeShape l p T.gauge.count rank J =
      cellShape (T := T) (p.axes l w D same) (fun i => rank (i.cast (congrArg CellMesh.count same).symm)) K := by
  intro J
  have tested : Fintype.card (NativeTested s J) =
      Fintype.card (TestedIndex (l.withCharges w D same) K) :=
    (tested_card l w D same K h).symm
  have pressure : Fintype.card (NativePressure s J) =
      Fintype.card (PressureDatum (l.withCharges w D same) (l.decodeWithPins w D same) K) :=
    (pressure_card l w D same K).symm
  have ht : Fintype.card ((s.mesh.cells J).tested : Type) = Fintype.card ((l.withCharges w D same).mesh.tested K) := by
    exact Fintype.card_congr (Equiv.cast (congrArg (fun t : Finset (ℤ × ℤ) => (t : Type))
      (cellLabels_eq same K CellMesh.tested).symm))
  have hr : Fintype.card ((s.mesh.cells J).resolved : Type) = Fintype.card ((l.withCharges w D same).mesh.resolved K) := by
    exact Fintype.card_congr (Equiv.cast (congrArg (fun t : Finset (ℤ × ℤ) => (t : Type))
      (cellLabels_eq same K CellMesh.resolved).symm))
  simp only [nativeShape, cellShape, CellPlan.axes, CellPlan.cell]
  rw [tested, pressure, ht, hr]
  rfl

theorem nativeWeightFactorWidth_eq {s : RowShift.Layout n} (l : FiniteLayout P s k) (w : Tensor P)
    (D : CellLayerData k C e m) (same : l.toLayout.mesh w = D.mesh)
    (p : CellPlan n) (rank : Fin n → ℕ) :
    weightFactorWidth (p.axes l w D same) (fun i => rank (i.cast (congrArg CellMesh.count same).symm)) =
      ∑ K, rank K * p.rows K := by
  exact (finCongr (congrArg CellMesh.count same).symm).sum_comp (fun K => rank K * p.rows K)

theorem nativeWeightFactorOffset_eq {s : RowShift.Layout n} (l : FiniteLayout P s k) (w : Tensor P)
    (D : CellLayerData k C e m) (same : l.toLayout.mesh w = D.mesh)
    (p : CellPlan n) (rank : Fin n → ℕ) (K : Fin D.mesh.count) :
    let e := finCongr (congrArg CellMesh.count same).symm
    (∑ i ∈ Finset.Iio K, rank (e i) * p.rows (e i)) =
      ∑ i ∈ Finset.Iio (e K), rank i * p.rows i := by
  intro e
  apply Finset.sum_bij (fun i _ => e i)
  · intro i hi
    simp only [Finset.mem_Iio, Fin.lt_def] at hi ⊢
    exact hi
  · intro i _ j _ eq
    exact e.injective eq
  · intro i hi
    refine ⟨e.symm i, ?_, e.apply_symm_apply i⟩
    simp only [Finset.mem_Iio, Fin.lt_def] at hi ⊢
    exact hi
  · intro i _
    rfl

theorem finiteEnumeration_cast {α β : Type} [a : Fintype α] [b : Fintype β]
    (h : α = β) (i : Fin (Fintype.card α)) :
    Equiv.cast h ((Fintype.equivFin α).symm i) =
      (Fintype.equivFin β).symm (i.cast (Fintype.card_congr (Equiv.cast h))) := by
  subst β
  have same : a = b := Subsingleton.elim _ _
  cases same
  rfl

/-- Runtime and native label orders enumerate the same static mesh labels. -/
theorem nativeLabelOrder_eq {M N : CellMesh} (same : M = N) (K : Fin N.count)
    (f : ∀ M : CellMesh, Fin M.count → Finset (ℤ × ℤ))
    (i : Fin (Fintype.card (f N K : Type))) :
    let J := K.cast (congrArg CellMesh.count same).symm
    let e := Equiv.cast (congrArg (fun x : Finset (ℤ × ℤ) => (x : Type)) (cellLabels_eq same K f))
    ((Fintype.equivFin (f M J : Type)).symm (i.cast (Fintype.card_congr e))).val =
      ((Fintype.equivFin (f N K : Type)).symm i).val := by
  subst N
  rfl

private theorem testedAddress_cast_labels (u v : Finset (ℤ × ℤ)) (eq : u = v)
    (c d : (ℤ × ℤ) → ℕ) (h : ∀ ι, c ι = d ι)
    (t : Σ i : u, Fin (c i.1)) :
    let v := Equiv.cast (testedTypeOfLabels_eq u v eq c d h) t
    (v.1.1, v.2.val) = (t.1.1, t.2.val) := by
  subst v
  have counts : c = d := funext h
  subst d
  rfl

/-- The ownership check's expected keys are indexed by the native row tests. -/
theorem nativeTestAddress_eq {s : RowShift.Layout n} (l : FiniteLayout P s k) (w : Tensor P)
    (D : CellLayerData k C e m) (same : l.toLayout.mesh w = D.mesh) (K : Fin D.mesh.count)
    (h : ∀ ι, D.rows.testCount K ι =
      (((RowFamily.findBlock s.rows (K.cast (congrArg CellMesh.count same).symm) ι).map
        fun i => (RowFamily.block s.rows i).tests).getD 0))
    (i : Fin (Fintype.card (TestedIndex D K))) :
    let J : Fin n := K.cast (congrArg CellMesh.count same).symm
    let j := (Fintype.equivFin (NativeTested s J)).symm (i.cast (tested_card l w D same K h))
    (j.1.1, j.2.val) = testedAddress ((Fintype.equivFin (TestedIndex D K)).symm i) := by
  intro J j
  have e := finiteEnumeration_cast (testedType_eq l w D same K h) i
  let t := (Fintype.equivFin (TestedIndex D K)).symm i
  change Equiv.cast (testedType_eq l w D same K h) t = j at e
  have address : (let y := Equiv.cast (testedType_eq l w D same K h) t
      (y.1.1,y.2.val)) = testedAddress t :=
    testedAddress_cast_labels _ _ (cellLabels_eq same K CellMesh.tested) _ _ h t
  dsimp only at address
  rwa [e] at address

end
end AlpogeBuckmaster.Translation.AssemblyEntryChecksNative
