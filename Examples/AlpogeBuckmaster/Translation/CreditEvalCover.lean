import Translation.CellCover
import Translation.CreditEvalChecks

namespace AlpogeBuckmaster.Translation.CreditEval
open NumericalCertificates Breakdown.CertCell Breakdown.CellCert.CellAnalysis
noncomputable section

/-- Assign a mesh rectangle to each rectangle of a finite grid covering the patch. -/
structure PatchCover (M : CellMesh) (nr nz : ℕ) where
  radial : Fin (nr+2) → ℝ
  height : Fin (nz+2) → ℝ
  owner : Fin (nr+1) → Fin (nz+1) → Fin M.count

structure PatchCover.Checks (g : PatchCover M nr nz) (P : Bridge.CreditPatch) : Prop where
  radialFirst : WeakOrder (g.radial 0) P.inner
  radialLast : WeakOrder P.outer (g.radial (Fin.last (nr+1)))
  heightFirst : WeakOrder (g.height 0) 0
  heightLast : WeakOrder P.height (g.height (Fin.last (nz+1)))
  rectangle : ∀ i j, let K := M.box (g.owner i j)
    WeakOrder K.r₁ (g.radial i.castSucc) ∧ WeakOrder (g.radial i.succ) K.r₂ ∧
      WeakOrder K.z₁ (g.height j.castSucc) ∧ WeakOrder (g.height j.succ) K.z₂

private theorem adjacent_cover (a : Fin (n+2) → ℝ) {x : ℝ}
    (lo : a 0 ≤ x) (hi : x ≤ a (Fin.last (n+1))) :
    ∃ i : Fin (n+1), a i.castSucc ≤ x ∧ x ≤ a i.succ := by
  induction n with
  | zero => exact ⟨0, lo, hi⟩
  | succ n ih =>
    by_cases h : x ≤ a (Fin.last (n+1)).castSucc
    · obtain ⟨i, h₁, h₂⟩ := ih (fun k => a k.castSucc) lo h
      exact ⟨i.castSucc, h₁, h₂⟩
    · exact ⟨Fin.last (n+1), le_of_lt (lt_of_not_ge h), hi⟩

/-- The grid checks cover every point of the physical patch with the same mesh. -/
theorem PatchCover.region_in_mesh (g : PatchCover M nr nz) (P : Bridge.CreditPatch) (h : g.Checks P) :
    P.region ⊆ ⋃ K, (M.box K).rect := by
  intro p hp
  have bounds : (P.inner ≤ p.1 ∧ p.1 ≤ P.outer) ∧ (0 ≤ p.2 ∧ p.2 ≤ P.height) := hp
  obtain ⟨i, ri₀, ri₁⟩ := adjacent_cover g.radial
    (((weakOrder_iff _ _).1 h.radialFirst).trans bounds.1.1)
    (bounds.1.2.trans ((weakOrder_iff _ _).1 h.radialLast))
  obtain ⟨j, zi₀, zi₁⟩ := adjacent_cover g.height
    (((weakOrder_iff _ _).1 h.heightFirst).trans bounds.2.1)
    (bounds.2.2.trans ((weakOrder_iff _ _).1 h.heightLast))
  obtain ⟨r₀,r₁,z₀,z₁⟩ := h.rectangle i j
  exact Set.mem_iUnion.mpr ⟨g.owner i j,
    ⟨⟨((weakOrder_iff _ _).1 r₀).trans ri₀, ri₁.trans ((weakOrder_iff _ _).1 r₁)⟩,
      ⟨((weakOrder_iff _ _).1 z₀).trans zi₀, zi₁.trans ((weakOrder_iff _ _).1 z₁)⟩⟩⟩

/-- Reuse a square cover when the patch's radial and height intervals fit inside it. -/
theorem region_in_mesh_of_squareChecks (s : CellMesh.Layout n) (walls : Tensor (CellMesh.Data n))
    (P : Bridge.CreditPatch) (H : ℝ)
    (fit : WeakOrder 0 P.inner ∧ WeakOrder P.outer H ∧ WeakOrder P.height H)
    (checks : ∀ ε : ℝ, 0 < ε → ∀ r z : ℝ, (CellCover.checks n).Mem walls (CellCover.tests ε H r z)) :
    P.region ⊆ ⋃ K, ((CellMesh.decodeMesh s walls).box K).rect := by
  intro p hp
  have bounds : (P.inner ≤ p.1 ∧ p.1 ≤ P.outer) ∧ (0 ≤ p.2 ∧ p.2 ≤ P.height) := hp
  obtain ⟨i,hi⟩ := CellCover.covers s walls H checks p
    ⟨⟨((weakOrder_iff _ _).1 fit.1).trans bounds.1.1, bounds.1.2.trans ((weakOrder_iff _ _).1 fit.2.1)⟩,
      ⟨bounds.2.1, bounds.2.2.trans ((weakOrder_iff _ _).1 fit.2.2)⟩⟩
  exact Set.mem_iUnion.mpr ⟨i, hi⟩

end
end AlpogeBuckmaster.Translation.CreditEval
