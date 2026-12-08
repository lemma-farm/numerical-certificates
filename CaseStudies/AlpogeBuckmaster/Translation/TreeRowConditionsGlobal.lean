import Certificate.TreeRowConditionsGlobal
import Auxiliary.ComplexEnclosureForms
import Translation.TreeCandidateData
import Auxiliary.ScalarBounds

namespace AlpogeBuckmaster.Translation.TreeRowConditions
open NumericalCertificates RealNode Breakdown.CertCell Assembly Matrix
open ComplexNode.CoordinateEvaluation
open private indexedSquares globalQuad from Certificate.TreeRowConditionsGlobal
noncomputable section

private def addresses (a : Fin k → Fin n) : Tensor (Flags k) :=
  fun u => (a (u 0)).val

private theorem indexedSquares_eval (a : Slot Γ (Flags k)) (x : Slot Γ (Vec n))
    (f : Fin k → Fin n) (y : Fin n → ℝ) (env : Tuple Tensor Γ)
    (ha : env.get a = addresses f) (hx : env.get x = fun u => y (u 0)) (o : Coord []) :
    (indexedSquares a x).eval env o = ∑ i, y (f i)^2 := by
  change (∑ u : Coord [k], ∑ v : Coord [n],
    (delta (env.get a u - (v 0).val) : ℝ) * (env.get x v)^2) = _
  rw [ha,hx]
  simp_rw [sumVector]
  change (∑ i, ∑ j : Fin n, (gate (f i) j : ℝ) * (y j)^2) = _
  simp [gate_cast, ite_mul]

private theorem globalQuad_eval (A : Slot Γ (Mat n n)) (x : Slot Γ (Vec n))
    (B : Tensor (Mat n n)) (y : Fin n → ℝ) (env : Tuple Tensor Γ)
    (hA : env.get A = B) (hx : env.get x = fun u => y (u 0)) (o : Coord []) :
    (globalQuad A x).eval env o = ComplexNode.tableQuad B y := by
  change (∑ a : Coord [n,n], ∑ u : Coord [n], ∑ v : Coord [n],
    env.get x u * env.get A a * env.get x v *
      (gate (a 0) (u 0) : ℝ) * (gate (a 1) (v 0) : ℝ)) = _
  rw [hA,hx]
  simp_rw [sumMatrix,sumVector]
  change (∑ i : Fin n, ∑ j : Fin n, ∑ u : Fin n, ∑ v : Fin n,
    y u * B (pairCoord i j) * y v * (gate i u : ℝ) * (gate j v : ℝ)) = _
  simp [gate_cast, mul_ite, ComplexNode.tableQuad]

private def residualArgs (A : Tensor (Mat n n)) (κ ζ : Fin k → Fin n)
    (c m p e : ℝ) (y : Fin n → ℝ) (ε : ℝ) :
    Tuple Tensor [Mat n n,Flags k,Flags k,R0,R0,R0,R0,Vec n,R0] :=
  .cons A (.cons (addresses κ) (.cons (addresses ζ) (.cons (fun _ => c) (.cons (fun _ => m)
    (.cons (fun _ => p) (.cons (fun _ => e) (.cons (fun u => y (u 0)) (.cons (fun _ => ε) .nil))))))))

set_option maxHeartbeats 450000 in
theorem globalResidual_eval (A : Tensor (Mat n n)) (κ ζ : Fin k → Fin n)
    (c m p e : ℝ) (y : Fin n → ℝ) (ε : ℝ) (o : Coord []) :
    ((globalResidual k n).eval (residualArgs A κ ζ c m p e y ε)).get .here o =
      -(c*m^2/(4*Real.pi)+e)*(∑ i, y (κ i)^2) -
        (∑ i, y (ζ i)^2)/(4*Real.pi*p) - ComplexNode.tableQuad A y + ε := by
  let g := [Mat n n,Flags k,Flags k,R0,R0,R0,R0,Vec n,R0]
  let env : Tuple Tensor g := residualArgs A κ ζ c m p e y ε
  let x : Slot g (Vec n) := .next (.next (.next (.next (.next (.next (.next .here))))))
  let M : Slot g (Mat n n) := .here
  let kappa : Slot g (Flags k) := .next .here
  let zeta : Slot g (Flags k) := .next (.next .here)
  let a := (indexedSquares kappa x).eval env
  let b := (indexedSquares zeta x).eval env
  let leaf := (globalQuad M x).eval env
  have ha (u : Coord []) : a u = ∑ i, y (κ i)^2 :=
    indexedSquares_eval kappa x κ y env rfl rfl u
  have hb (u : Coord []) : b u = ∑ i, y (ζ i)^2 :=
    indexedSquares_eval zeta x ζ y env rfl rfl u
  have hleaf (u : Coord []) : leaf u = ComplexNode.tableQuad A y :=
    globalQuad_eval M x A y env rfl rfl u
  change (∑ ua : Coord [], ∑ ub : Coord [], ∑ _ : Coord [], ∑ _ : Coord [],
    ∑ _ : Coord [], ∑ _ : Coord [], ∑ ul : Coord [], ∑ _ : Coord [],
    (-(c*m^2/(4*Real.pi)+e)*a ua - b ub/(4*Real.pi*p) - leaf ul + ε)) = _
  simp only [ha,hb,hleaf,sum_scalar]

/-- The arguments shared by the tree-global replay and the paper reduction. -/
def GlobalPasses (A : Tensor (Mat n n)) (κ ζ : Fin k → Fin n) (c m p e : ℝ) : Prop :=
  ∀ (y : Fin n → ℝ) (ε : ℝ), 0 < ε → ∀ o,
    0 < ((globalResidual k n).eval (residualArgs A κ ζ c m p e y ε)).get .here o

set_option maxHeartbeats 450000 in
theorem GlobalPasses.bound {A : Tensor (Mat n n)} {κ ζ : Fin k → Fin n} {c m p e : ℝ}
    (pass : GlobalPasses A κ ζ c m p e) (y : Fin n → ℝ) :
    ComplexNode.tableQuad A y ≤ -(c*m^2/(4*Real.pi)+e)*(∑ i, y (κ i)^2) -
      (∑ i, y (ζ i)^2)/(4*Real.pi*p) := by
  apply sub_nonneg.mp
  apply (nonnegative_iff_positive_slack _).mpr
  intro ε hε
  let o : Coord [] := fun i => Fin.elim0 i
  exact globalResidual_eval A κ ζ c m p e y ε o ▸ pass y ε hε o

attribute [local irreducible] GlobalPasses

variable {D : CellLayerData k C nE nM} {R : CellCalculus.CellCalculusEntry D}

private theorem quad_reindex (A : Tensor (Mat n n)) (h : α ≃ Fin n) [Fintype α] (y : α → ℝ) :
    y ⬝ᵥ ((fun i j => A (pairCoord (h i) (h j))) *ᵥ y) = ComplexNode.tableQuad A (fun i => y (h.symm i)) := by
  simp only [dotProduct,Matrix.mulVec,ComplexNode.tableQuad,Finset.mul_sum]
  rw [← h.sum_comp]
  apply Finset.sum_congr rfl
  intro i _
  rw [← h.sum_comp]
  simp only [Equiv.symm_apply_apply,mul_assoc]

private theorem globalTableBound (A : Tensor (Mat n n)) (index : α ≃ Fin n)
    [Fintype α] (κ ζ : Fin k → α) (c m p e : ℝ) (y : α → ℝ)
    (pass : GlobalPasses A (fun i => index (κ i)) (fun i => index (ζ i)) c m p e) :
    y ⬝ᵥ ((fun i j => A (pairCoord (index i) (index j))) *ᵥ y) ≤
      -(c*m^2/(4*Real.pi)+e)*(∑ i, y (κ i)^2) -
        ∑ i, y (ζ i)^2/(4*Real.pi*p) := by
  have checked := GlobalPasses.bound (A := A) (κ := fun i => index (κ i)) (ζ := fun i => index (ζ i))
    (c := c) (m := m) (p := p) (e := e) pass (fun i => y (index.symm i))
  have bound : ComplexNode.tableQuad A (fun i => y (index.symm i)) ≤
      -(c*m^2/(4*Real.pi)+e)*(∑ i, y (κ i)^2) -
        ∑ i, y (ζ i)^2/(4*Real.pi*p) := by
    simpa only [Equiv.symm_apply_apply,Finset.sum_div] using checked
  exact (quad_reindex A index y).le.trans bound

set_option maxHeartbeats 450000 in
/-- This comparison uses the very global matrix installed by the tree decoder and
the scalars of the original cell data. -/
theorem global_eq (s : TreeCandidate.Layout R) (d : TreeCandidate.Tables s)
    (W : RowEntry D R (TreeCandidate.decode s d)) (e : ℝ)
    (pass : GlobalPasses d.global (fun i => finSumFinEquiv (.inl (W.kappa i)))
      (fun i => finSumFinEquiv (.inr (W.zeta i))) D.coercivity D.cert.multiplierWeight D.pinWeight e) :
    ∀ y : (TreeCandidate.decode s d).Slaved ⊕ (TreeCandidate.decode s d).Free → ℝ,
      (haveI := (TreeCandidate.decode s d).slavedFintype
       haveI := (TreeCandidate.decode s d).freeFintype
       y ⬝ᵥ ((TreeCandidate.decode s d).globalLeaf *ᵥ y)) ≤
        globalForm D e (fun i => y (Sum.inl (W.kappa i))) (fun i => y (Sum.inr (W.zeta i))) := by
  intro y
  let _ : Fintype (TreeCandidate.decode s d).Slaved := (TreeCandidate.decode s d).slavedFintype
  let _ : Fintype (TreeCandidate.decode s d).Free := (TreeCandidate.decode s d).freeFintype
  exact globalTableBound d.global finSumFinEquiv
    (fun i => .inl (W.kappa i)) (fun i => .inr (W.zeta i))
    D.coercivity D.cert.multiplierWeight D.pinWeight e y pass

end
end AlpogeBuckmaster.Translation.TreeRowConditions
