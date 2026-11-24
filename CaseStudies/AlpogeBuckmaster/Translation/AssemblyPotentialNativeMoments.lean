import Translation.AssemblyPotentialIntegrated
import Translation.AssemblyCellLayer
import Translation.AssemblyEliminationHead
import Translation.AssemblyElimination

namespace AlpogeBuckmaster.Translation.AssemblyPotential
open Breakdown.CertCell Assembly CellCalculus
open Breakdown.CellCert.CellFormula (quadFormValue)
open NumericalCertificates ComplexNode AssemblyCellBlocks AssemblyElimination AssemblyGamma Matrix
open AssemblyRows (WeakMargins)
open private atMatrix from Translation.AssemblyPotentialKept
noncomputable section

variable {D : CellLayerData k C e m} {R : CellCalculusEntry D} {T : TreeEntry D R}

private def coeff3 (v : Fin n) (i j : Fin (d + 1)) : Coord [n, d + 1, d + 1] :=
  Fin.cases v (Fin.cases i (Fin.cases j (fun l => Fin.elim0 l)))

private def coeff4 (u v : Fin n) (i j : Fin (d + 1)) : Coord [n, n, d + 1, d + 1] :=
  Fin.cases u (coeff3 v i j)

/-- A shared candidate supplies the density coefficients and the port
projection coefficients on the same native variable ordering. -/
structure MomentViews (P : TensorTy) (L : Axes D R) (Q : CouplingEntries D R) where
  keptDegree : Fin D.mesh.count → ℕ
  portDegree : Fin D.mesh.count → ℕ
  kept : ∀ K, KeptTerm Q K → TensorMap [P]
    [⟨.complex, [(L.cell K).vars, (L.cell K).vars, keptDegree K + 1, keptDegree K + 1]⟩]
  port : ∀ K, D.mesh.resolved K → Fin 12 → TensorMap [P]
    [⟨.complex, [(L.cell K).vars, portDegree K + 1, portDegree K + 1]⟩]
  projection : ∀ K (ι : D.mesh.resolved K) (j : Fin 12), TensorMap [P]
    [⟨.complex, [(L.cell K).vars, tailDegree (R := R) K ι j + 1, tailDegree (R := R) K ι j + 1]⟩]

private def read (f : TensorMap [P] [U]) (w : Tensor P) : Tensor U :=
  (f.eval (.cons w .nil)).get .here

def MomentViews.keptPolys {L : Axes D R} {Q : CouplingEntries D R} (v : MomentViews P L Q)
    (w : Tensor P) : KeptPolys Q :=
  fun K term i j => physical (fun a b => read (v.kept K term) w (coeff4 (L.var K i) (L.var K j) a b))

def MomentViews.portPolys {L : Axes D R} {Q : CouplingEntries D R} (v : MomentViews P L Q)
    (w : Tensor P) : PortPolys D R where
  field K ι j d := physical (fun a b => read (v.port K ι j) w (coeff3 (L.var K d) a b))
  project K ι j d a b := read (v.projection K ι j) w (coeff3 (L.var K d) a b)

/-- The potential residual uses exactly the finite row-range columns of
the native elimination. -/
def nativeRange (W : RowEntry D R T) (K : Fin D.mesh.count)
    (c : RangeColumn T K ≃ Fin n) : Matrix (CellVars D R K) (Fin n) ℂ :=
  (rowRangeMatrixWithHead W K (finiteHeadUnit K)).submatrix id c.symm

theorem nativeRange_covers (W : RowEntry D R T) (K : Fin D.mesh.count)
    (c : RangeColumn T K ≃ Fin n) (layouts : IsCellModeLayouts D.azimuthOrder D.mesh K (R.layouts K))
    (x : CellVars D R K → ℂ) (hx : InRowRange W K x) :
    ∃ z : Fin n → ℝ, x = nativeRange W K c *ᵥ (fun i => (z i : ℂ)) := by
  have h := funext fun ι => finiteHeadUnit_eq (R := R) K ι layouts
  simpa only [nativeRange, h, rowRangeMatrix] using rowRange_covers W K c x hx

/-- Test the real restriction of the complex Gram to the physical row
coordinates, as in the elimination residual. -/
def gramOnRange {V : Type} [Fintype V] (B : Matrix V (Fin n) ℂ) (H : Matrix V V ℂ)
    : Matrix (Fin n) (Fin n) ℂ :=
  (Bᴴ * H * B).map fun x => (x.re : ℂ)

theorem gramOnRange_sound {V : Type} [Fintype V] (B : Matrix V (Fin n) ℂ) (H : Matrix V V ℂ)
    (test : Passes (weakForm n) (matrixTable (Equiv.refl _) (gramOnRange B H))) (z : Fin n → ℝ) :
    0 ≤ quadFormValue H (B *ᵥ (fun i => (z i : ℂ))) := by
  have h := matrix_nonneg (Equiv.refl _) _ test (fun i => (z i : ℂ))
  rw [gramOnRange, form_real_input, form_restrict] at h
  exact h

structure RangeMomentChecks {L : Axes D R} {Q : CouplingEntries D R}
    (A : AssemblyEntry D R) (W : RowEntry D R T) (width : Fin D.mesh.count → ℕ)
    (column : ∀ K, RangeColumn T K ≃ Fin (width K)) (v : MomentViews P L Q)
    (w : Tensor P) : Prop where
  density : ∀ K (term : KeptTerm Q K) (z : Fin (width K) → ℝ), ∀ p ∈ (D.mesh.box K).rect,
    let x := nativeRange W K (column K) *ᵥ (fun i => (z i : ℂ))
    WeakMargins (fun _ : Fin 1 =>
      -(density K term x p - quadFormValue (atMatrix (v.keptPolys w K term) p) x) ^ 2)
  port : PortChecks Q (v.portPolys w)
  keptGram : ∀ K, Passes (weakForm (width K)) (matrixTable (Equiv.refl _)
    (gramOnRange (nativeRange W K (column K)) (keptResidual A Q (v.keptPolys w) K)))
  portGram : ∀ K, Passes (weakForm (width K)) (matrixTable (Equiv.refl _)
    (gramOnRange (nativeRange W K (column K)) (portResidual Q (v.portPolys w) K)))

theorem RangeMomentChecks.keptCheck {L : Axes D R} {Q : CouplingEntries D R}
    {A : AssemblyEntry D R} {W : RowEntry D R T} {width : Fin D.mesh.count → ℕ}
    {column : ∀ K, RangeColumn T K ≃ Fin (width K)} {v : MomentViews P L Q} {w : Tensor P}
    (h : RangeMomentChecks A W width column v w) (cell : CellCalculusConditions D R) :
    KeptChecks Q (InRowRange W) (v.keptPolys w) := by
  intro K term x hx p hp
  obtain ⟨z, rfl⟩ := nativeRange_covers W K (column K) (cell.layouts_valid K) x hx
  exact h.density K term z p hp

theorem RangeMomentChecks.margins {L : Axes D R} {Q : CouplingEntries D R}
    {A : AssemblyEntry D R} {W : RowEntry D R T} {width : Fin D.mesh.count → ℕ}
    {column : ∀ K, RangeColumn T K ≃ Fin (width K)} {v : MomentViews P L Q} {w : Tensor P}
    (h : RangeMomentChecks A W width column v w) (mesh : IsCellMesh D.mesh)
    (cell : CellCalculusConditions D R) :
    (∀ K x, InRowRange W K x → 0 ≤ keptMargin A Q K x) ∧
    (∀ K x, InRowRange W K x → 0 ≤ portMargin Q K x) := by
  constructor
  · intro K x hx
    rw [← keptResidual_eval (h.keptCheck cell) mesh K x hx]
    obtain ⟨z, rfl⟩ := nativeRange_covers W K (column K) (cell.layouts_valid K) x hx
    exact gramOnRange_sound _ _ (h.keptGram K) z
  · intro K x hx
    rw [← portResidual_eval h.port mesh K x]
    obtain ⟨z, rfl⟩ := nativeRange_covers W K (column K) (cell.layouts_valid K) x hx
    exact gramOnRange_sound _ _ (h.portGram K) z

end
end AlpogeBuckmaster.Translation.AssemblyPotential
