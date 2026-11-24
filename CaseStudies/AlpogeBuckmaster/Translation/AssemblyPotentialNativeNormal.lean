import Certificate.AssemblyPotentialNativeNormal
import Translation.AssemblyGammaProjection
import Translation.AssemblyGammaNativeMoments
import Auxiliary.EnergyLeafLowSlots

namespace AlpogeBuckmaster.Translation.AssemblyPotential
open NumericalCertificates RealNode ComplexNode PlaneJoins
open Breakdown.CertCell Breakdown.CellCert.CellAnalysis
open AssemblyGamma MvPolynomial
open private intMoment intMoment_eq gate_fin finitePair_monomial from Translation.AssemblyGammaNativeMoments
open private appendSlack from Certificate.EntryChargeTableChecks
open private sum_cons from Auxiliary.EnergyLeafLowSlots
noncomputable section

private def wallArgs (box : CellBox) : Tuple Tensor Walls :=
  .cons (fun _ => box.r₁) (.cons (fun _ => box.r₂)
    (.cons (fun _ => box.z₁) (.cons (fun _ => box.z₂) .nil)))

private abbrev coeff3 (v : Fin n) (i j : Fin (d+1)) : Coord [n,d+1,d+1] :=
  Fin.cases v (pairCoord i j)

private def column (f : Tensor (PortColumns n d)) (v : Fin n) : Poly :=
  physical (fun i j => f (coeff3 v i j))

private theorem finitePair_column (f : Tensor (PortColumns n d)) (box : CellBox)
    (valid : IsCellBox box) (radial : Bool) (v : Fin n) (i j : Fin (e+1)) :
    finitePair box (if radial then X 0 else 1) (column f v) (monomial i.val j.val) =
      ∑ a : Fin (d+1), ∑ b : Fin (d+1), f (coeff3 v a b) *
        ((EnergyLeaf.powerMoment box.r₁ box.r₂ (a.val+i.val+(if radial then 1 else 0)) *
          EnergyLeaf.powerMoment box.z₁ box.z₂ (b.val+j.val) : ℝ) : ℂ) := by
  let F : Tensor (PolyColumns 1 n d) := fun o => f (coeff3 (o 1) (o 2) (o 3))
  exact finitePair_monomial F box valid radial 0 v i j

theorem normalEntry_eval (f : Tensor (PortColumns n d)) (box : CellBox)
    (valid : IsCellBox box) (radial : Bool) (v : Fin n) (i j : Fin (e+1)) :
    (normalEntry n d v i.val j.val radial).eval (.cons f (wallArgs box)) =
      .cons (fun _ => finitePair box (if radial then X 0 else 1) (column f v)
        (monomial i.val j.val)) .nil := by
  apply congrArg (fun f : Tensor C0 => Tuple.cons f .nil)
  funext o
  let shift : ℤ := if radial then 1 else 0
  change (∑ u : Coord [n,d+1,d+1], ∑ _ : Coord [], ∑ _ : Coord [],
      ∑ _ : Coord [], ∑ _ : Coord [], f u * ((intMoment box.r₁ box.r₂
        ((u 1).val+i.val+shift) * intMoment box.z₁ box.z₂ ((u 2).val+j.val) : ℝ) : ℂ) *
        gate (k := .complex) (u 0).val v.val) = _
  have unit (z : ℂ) : (∑ _ : Coord [], z) = z := by simp [Coord]
  simp_rw [unit]
  rw [sum_cons]
  simp_rw [sumMatrix]
  change (∑ g : Fin n, ∑ a : Fin (d+1), ∑ b : Fin (d+1), f (coeff3 g a b) *
    ((intMoment box.r₁ box.r₂ (a.val+i.val+shift) *
      intMoment box.z₁ box.z₂ (b.val+j.val) : ℝ) : ℂ) *
      gate (k := .complex) g.val v.val) = _
  have shift_cast : shift = ((if radial then 1 else 0 : ℕ) : ℤ) := by cases radial <;> rfl
  rw [finitePair_column f box valid radial v i j]
  simp only [gate_fin,mul_ite,mul_one,mul_zero,Finset.sum_ite_irrel,
    Finset.sum_const_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true,
    shift_cast,← Int.natCast_add,intMoment_eq]

private theorem appendSlack_eval (f : TensorMap [P] outputs) (w : Tensor P) (ε : ℝ) :
    (appendSlack f).eval (.cons w (.cons (fun _ => ε) .nil)) =
      (f.eval (.cons w .nil)).append (.cons (fun _ => ε) .nil) := by
  rw [appendSlack,TensorMap.pairMaps_eval,TensorMap.pipeMaps_eval]
  rfl

private theorem normalZero_eval (a b : ℂ) (ε : ℝ) :
    normalZero.eval (.cons (fun _ => a) (.cons (fun _ => b) (.cons (fun _ => ε) .nil))) =
      .cons (fun _ => ε - ‖a-b‖^2) .nil := by
  apply congrArg (fun f : Tensor R0 => Tuple.cons f .nil)
  funext o
  change (∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [],
    (ε - ((a.re-b.re)^2 + (a.im-b.im)^2))) = _
  rw [Complex.sq_norm]
  simp [Coord,Complex.normSq_apply,pow_two]

theorem normalRegion_eval (field : TensorMap [P] [PortColumns n d])
    (projection : TensorMap [P] [PortColumns n e]) (walls : TensorMap [P] Walls)
    (w : Tensor P) (box : CellBox) (valid : IsCellBox box)
    (wallEq : walls.eval (.cons w .nil) = wallArgs box)
    (v : Fin n) (i j : Fin (e+1)) (axis : Bool) (boundary : axis = decide (box.r₁ = 0)) (ε : ℝ) :
    let f := column ((field.eval (.cons w .nil)).get .here) v
    let c := column ((projection.eval (.cons w .nil)).get .here) v
    (normalRegion field projection walls v i j axis).residuals.eval (.cons w (.cons (fun _ => ε) .nil)) =
      .cons (fun _ => ε - ‖finitePair box (lineWeight box)
        (radialHat box * f - c) (monomial i.val j.val)‖^2) .nil := by
  intro f c
  have one {U : TensorTy} (x : Tuple Tensor [U]) : x = .cons (x.get .here) .nil := by
    cases x with | cons u us => cases us; rfl
  have F := one (field.eval (.cons w .nil))
  have Q := one (projection.eval (.cons w .nil))
  unfold normalRegion
  simp only [TensorMap.pipeMaps_eval,appendSlack_eval,TensorMap.pairMaps_eval]
  rw [F,Q,wallEq]
  simp only [Tuple.append]
  rw [normalEntry_eval _ box valid, normalEntry_eval _ box valid]
  simp only [Tuple.append]
  rw [normalZero_eval]
  rw [finitePair_sub_left box valid]
  have weight : (if axis then X 0 else 1 : Poly) = lineWeight box := by
    by_cases h : box.r₁ = 0 <;> simp [boundary,lineWeight,h]
  have mulWeight : lineWeight box * radialHat box = X 0 := by
    by_cases h : box.r₁ = 0 <;> simp [lineWeight,radialHat,h]
  change (Tuple.cons (fun _ => ε - ‖finitePair box (X 0) f (monomial i.val j.val) -
    finitePair box (if axis then X 0 else 1) c (monomial i.val j.val)‖^2) .nil : Tuple Tensor [R0]) = _
  rw [weight]
  simp only [finitePair,← mul_assoc, mulWeight]

end
end AlpogeBuckmaster.Translation.AssemblyPotential
