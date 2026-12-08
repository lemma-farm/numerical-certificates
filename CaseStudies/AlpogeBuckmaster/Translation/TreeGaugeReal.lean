import Translation.TreeGaugeKeys
import NumericalCertificates.Auxiliary

namespace AlpogeBuckmaster.Translation.TreeGauge
open NumericalCertificates RealNode
open Breakdown.CertCell Breakdown.CellCert.CellCoordinates
noncomputable section

private def gate (i j : ℕ) : ℝ := ((if (i : ℤ)-j=0 then 1 else 0 : ℤ) : ℝ)

private theorem gate_eq (i j : Fin n) : gate i.val j.val = if i=j then 1 else 0 := by
  simp [gate,sub_eq_zero,Fin.ext_iff.symm,apply_ite]

theorem geometry_eval (strict : Tensor (Flags n)) (coord : Tensor (Vec n))
    (ε : ℝ) (i : Fin n) :
    ((geometry n).eval (.cons strict (.cons coord (.cons (fun _ => ε) .nil)))).get .here (vecCoord i) =
      coord (vecCoord i) + (if strict (vecCoord i) = 0 then ε else 0) := by
  change (∑ u : Coord [n], ∑ v : Coord [n], ∑ _ : Coord [],
    (coord v + ((if strict u = 0 then 1 else 0 : ℤ) : ℝ)*ε) * gate i.val (u 0).val * gate i.val (v 0).val) = _
  have sum_empty (x : ℝ) : (∑ _ : Coord [], x) = x := by simp [Coord]
  simp_rw [sum_empty,sumVector]
  change (∑ u : Fin n, ∑ v : Fin n,
    (coord (vecCoord v) + ((if strict (vecCoord u) = 0 then 1 else 0 : ℤ) : ℝ)*ε) *
      gate i.val u.val * gate i.val v.val) = _
  simp [gate_eq,mul_ite]

/-- The radial level or lower radial endpoint tested by the half-plane
condition. The private constructor has no geometric restriction. -/
def geometryData : SkeletonKey → Bool × ℝ
  | .velocity _ rad lev lo _ _ _ _ | .gradient _ rad lev lo _ _ _ _ | .pressure _ rad lev lo _ _ _ =>
      if rad then (true,lev) else (false,lo)
  | .corner _ p _ => (true,p.1)
  | .stream p => (false,p.1)
  | .private_ => (false,0)

theorem geometryData_iff (key : SkeletonKey) :
    (if (geometryData key).1 then 0 < (geometryData key).2 else 0 ≤ (geometryData key).2) ↔
      GaugeKey.KeyInHalfPlane key := by
  cases key <;> simp [geometryData,GaugeKey.KeyInHalfPlane] <;> split <;> rfl

def geometryTests (keys : Fin rows → SkeletonKey) (ε : ℝ) : Tuple Tensor [Flags rows,Vec rows,R0] :=
  .cons (fun u => if (geometryData (keys (u 0))).1 then 1 else 0)
    (.cons (fun u => (geometryData (keys (u 0))).2) (.cons (fun _ => ε) .nil))

theorem geometryChecks_iff (keys : Fin rows → SkeletonKey) :
    (∀ ε : ℝ, 0 < ε → allPositive [[rows]] ((geometry rows).eval (geometryTests keys ε))) ↔
      ∀ i, GaugeKey.KeyInHalfPlane (keys i) := by
  have pointwise (ε : ℝ) (i : Fin rows) :
      ((geometry rows).eval (geometryTests keys ε)).get .here (vecCoord i) =
        (geometryData (keys i)).2 + if (geometryData (keys i)).1 then 0 else ε := by
    simp only [geometryTests,geometry_eval]
    change (geometryData (keys i)).2 +
      (if (if (geometryData (keys i)).1 then (1 : ℤ) else 0) = 0 then ε else 0) = _
    cases (geometryData (keys i)).1 <;> simp
  have head (out : Tuple Tensor [Vec rows]) :
      allPositive [[rows]] out ↔ ∀ i : Fin rows, 0 < out.get .here (vecCoord i) := by
    cases out with | cons v out =>
    cases out
    change ((∀ u : Coord [rows], 0 < v u) ∧ True) ↔ _
    refine ⟨fun h i => h.1 _, fun h => ⟨fun u => ?_, trivial⟩⟩
    have e : vecCoord (u 0) = u := by
      funext j
      exact Fin.cases rfl (fun j => Fin.elim0 j) j
    exact e ▸ h (u 0)
  simp only [head,pointwise,← geometryData_iff]
  constructor
  · intro checks i
    by_cases h : (geometryData (keys i)).1 = true
    · simpa [h] using checks 1 zero_lt_one i
    · simp only [h,Bool.false_eq_true,ite_false]
      apply (nonnegative_iff_positive_slack _).2
      intro ε hε
      simpa [h] using checks ε hε i
  · intro valid ε hε i
    by_cases h : (geometryData (keys i)).1 = true
    · simpa [h] using valid i
    · have hcoord : 0 ≤ (geometryData (keys i)).2 := by simpa [h] using valid i
      simpa [h] using add_pos_of_nonneg_of_pos hcoord hε

variable {k : ℕ} {C : Type} {nE nM : ℕ} {D : CellLayerData k C nE nM}
    {R : CellCalculus.CellCalculusEntry D}

abbrev SkeletonRow (R : CellCalculus.CellCalculusEntry D) :=
  Σ K : Fin D.mesh.count, CellCalculus.CellVar D.mesh K (R.layouts K)

def rowKey (R : CellCalculus.CellCalculusEntry D) (a : SkeletonRow R) : SkeletonKey :=
  keyOf ((R.layouts a.1).layout a.2.1.1) a.2.2

def rowLabel (R : CellCalculus.CellCalculusEntry D) (a : SkeletonRow R) : ℤ × ℤ :=
  a.2.1.1

/-- Evaluate the mode test on the finite slaved-coordinate numbering. -/
def realModeCheck (T : TreeEntry D R) (slave : T.Slaved ≃ Fin width) : Bool :=
  modesPass
    (fun i => (T.evalCell (slave.symm i)).isNone && (T.evalKappa (slave.symm i)).isNone &&
      (T.skelKey (slave.symm i)).isSome)
    (fun i => ((T.skelKey (slave.symm i)).map fun p => p.1.1).getD 0)
    (fun i => (T.skelKey (slave.symm i)).bind fun p => GaugeKey.keyMode p.2)

/-- The two finite tests establish the actual real-key predicates. The row
numbering covers every datum, including datums with private keys. -/
theorem realKeyConditions_of_checks (T : TreeEntry D R) (slave : T.Slaved ≃ Fin width)
    (row : SkeletonRow R ≃ Fin rows)
    (mode : realModeCheck T slave = true)
    (geom : ∀ ε : ℝ, 0 < ε → allPositive [[rows]]
      ((geometry rows).eval (geometryTests (rowKey R ∘ row.symm) ε))) : T.RealKeyConditions := by
  constructor
  · intro a ι key hkey hcell hκ
    unfold realModeCheck modesPass at mode
    have check := of_decide_eq_true mode (slave a)
    simpa only [Equiv.symm_apply_apply,hkey,hcell,hκ,Option.isNone_none,
      Option.isSome_some,Bool.and_self,Option.map_some,Option.getD_some,Option.bind_some,true_implies]
      using check
  · intro K d
    have h := (geometryChecks_iff _).mp geom (row ⟨K,d⟩)
    change GaugeKey.KeyInHalfPlane (rowKey R (row.symm (row ⟨K,d⟩))) at h
    rw [row.symm_apply_apply] at h
    exact h

end
end AlpogeBuckmaster.Translation.TreeGauge
