import Certificate.FarFieldDomain
import Translation.CellCover

namespace AlpogeBuckmaster.Translation.FarField

open NumericalCertificates RealNode Breakdown Breakdown.CertCell Breakdown.CellCert.CellAnalysis
open private withVars restrictIndex scalarSlot from NumericalCertificates.DSL
open private sumPositions lookup from NumericalCertificates.Real
open private point best bestClearance_tuple best_nonneg clearance_nonneg from Translation.CellCover
noncomputable section

abbrev scalar (x : ℝ) : Tensor R0 := fun _ => x
def scalarCoord : Coord [] := fun i => Fin.elim0 i

def planeTests (ε : ℝ) (p : ℝ × ℝ) : Tuple Tensor PlaneTests :=
  .cons (scalar ε) (.cons (scalar p.1) (.cons (scalar p.2) .nil))

private theorem exterior_eval (walls : Tensor (CellMesh.Data n)) (ε r z : ℝ) :
    (exteriorDomain n).residuals.eval (.cons walls (planeTests ε (r,z))) =
      .cons (scalar ε) (.cons (scalar r) (.cons (scalar z)
        (.cons (scalar (-best walls r z (List.finRange n))) .nil))) := by
  simp only [exteriorDomain, TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval]
  change (.cons (a := R0) (scalar ε) (.cons (a := R0) (scalar r) (.cons (a := R0) (scalar z) .nil))
    : Tuple Tensor [R0,R0,R0]).append
      (negateClearance.eval ((CellCover.bestClearance (List.finRange n)).eval (point walls r z))) = _
  rw [bestClearance_tuple]
  change Tuple.cons (scalar ε) (.cons (scalar r) (.cons (scalar z)
        (.cons (scalar (∑ _ : Coord [], -best walls r z (List.finRange n))) .nil))) = _
  simp [Coord]

theorem exteriorDomain_mem (s : CellMesh.Layout n) (walls : Tensor (CellMesh.Data n))
    (ε : ℝ) (p : ℝ × ℝ) :
    (exteriorDomain n).Mem walls (planeTests ε p) ↔
      0 < ε ∧ p ∈ (CellMesh.decodeMesh s walls).exterior ∩ halfPlane := by
  rcases p with ⟨r,z⟩
  have outside :
      best walls r z (List.finRange n) < 0 ↔
        ¬ (r,z) ∈ (CellMesh.decodeMesh s walls).region := by
    rw [← not_le, best_nonneg]
    simp only [List.mem_finRange, true_and, clearance_nonneg, Breakdown.CertCell.CellMesh.region,
      Set.mem_iUnion, CellMesh.decodeMesh]
  unfold Region.Mem
  change allPositive [[], [], [], []] ((exteriorDomain n).residuals.eval
    (.cons walls (planeTests ε (r,z)))) ↔ _
  rw [exterior_eval]
  constructor
  · intro h
    have hr := h.2.1 scalarCoord
    have hz := h.2.2.1 scalarCoord
    exact ⟨h.1 scalarCoord, ⟨⟨⟨le_of_lt hr, le_of_lt hz⟩,
      outside.1 (neg_pos.mp (h.2.2.2.1 scalarCoord))⟩, ⟨hr,hz⟩⟩⟩
  · rintro ⟨he, ⟨hex, hr, hz⟩⟩
    exact ⟨fun _ => he, fun _ => hr, fun _ => hz,
      fun _ => neg_pos.mpr (outside.2 hex.2), trivial⟩

/-- Static chart and mesh checks can be read at an admitted point even when
the mesh has no cells. -/
theorem exists_exterior (M : Breakdown.CertCell.CellMesh) :
    ∃ p, p ∈ M.exterior ∩ halfPlane := by
  let r : ℝ := 1 + ∑ i, |(M.box i).r₂|
  have hpos : 0 < r := add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  refine ⟨(r,1), ⟨⟨⟨hpos.le, show (0 : ℝ) ≤ 1 from zero_le_one⟩, ?_⟩, hpos, show (0 : ℝ) < 1 from zero_lt_one⟩⟩
  intro h
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp h
  have hs : |(M.box i).r₂| ≤ ∑ j, |(M.box j).r₂| :=
    Finset.single_le_sum (f := fun j => |(M.box j).r₂|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
  have hi' : r ≤ (M.box i).r₂ := hi.1.2
  linarith only [hi', hs, le_abs_self (M.box i).r₂, show r = 1 + ∑ j, |(M.box j).r₂| from rfl]

theorem cylindricalPoint_eval (r z θ : ℝ) :
    cylindricalPoint.eval (.cons (scalar r) (.cons (scalar z) (.cons (scalar θ) .nil))) =
      .cons (fun i => cylPoint r θ z (i 0)) .nil := by
  apply congrArg (fun v : Tensor (Vec 3) => (Tuple.cons v .nil : Tuple Tensor [Vec 3]))
  funext i
  simp only [withVars, scalarSlot, Tuple.get]
  conv_lhs =>
    dsimp only [Step.eval, sumPositions, lookup, selectTensors, restrictIndex, indexEq, Expr.fromInteger,
      Expr.eval, HAdd.hAdd, Add.add, HMul.hMul, Mul.mul, HSub.hSub, Sub.sub, OfNat.ofNat]
  simp only [Tuple.get]
  simp [Coord, scalar]
  change (if ((i 0).val : ℤ) - 0 = 0 then (1 : ℝ) else 0) * r * Real.cos θ +
    (if ((i 0).val : ℤ) - 1 = 0 then (1 : ℝ) else 0) * r * Real.sin θ +
    (if ((i 0).val : ℤ) - 2 = 0 then (1 : ℝ) else 0) * z = _
  generalize hu : i 0 = j
  fin_cases j <;> norm_num [cylPoint, PiLp.add_apply, Fin.ext_iff]

end
end AlpogeBuckmaster.Translation.FarField
