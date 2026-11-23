import Translation.CellReductionCreditSideTrace
import Auxiliary.TreePivot

namespace AlpogeBuckmaster.Translation.CellReductionCredit
open NumericalCertificates RealNode Breakdown.CertCell Polynomial
open CellCalculusRecord (PatchLayout)
open SignedTree (sumForms formCoord)
open private read endpoint from Translation.CellReductionCreditPlanar
open private readTuple endpoint_eval from Translation.CellReductionCreditPlanarChecks
open private coefficient radialPolynomial bottomPolynomial from Translation.CreditPhysicalTests
open private sumMat sumMat_eval from Translation.CellReductionCreditSideTrace
open TensorMap (pipeMaps_eval pairMaps_eval)
noncomputable section

private def powerCoefficient (lo hi : ℝ) (n e : ℕ) : ℝ :=
  ((hi-lo)⁻¹)^n * ((-lo)^(n-e) * n.choose e)

private theorem radialCoefficient (p : Bridge.CreditPatch) (n e : ℕ) :
    ((radialPolynomial p)^n).coeff e = powerCoefficient p.inner p.outer n e := by
  unfold radialPolynomial powerCoefficient
  rw [mul_pow, ← Polynomial.C_pow, Polynomial.coeff_C_mul]
  rw [show (X - C p.inner : ℝ[X]) = X + C (-p.inner) by simp [sub_eq_add_neg],
    Polynomial.coeff_X_add_C_pow]

private theorem bottomCoefficient (p : Bridge.CreditPatch)
    (A : Tensor (CreditPatch.PhysicalTestCoefficients p.testCount dr dz)) (i : Fin p.testCount) (e : ℕ) :
    (bottomPolynomial p A i).coeff e =
      ∑ a : Fin (dr+1), coefficient A i a 0 *
        (powerCoefficient p.inner p.outer (a.val+1) e - powerCoefficient p.inner p.outer (a.val+2) e) := by
  unfold bottomPolynomial
  rw [finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro a _
  rw [Polynomial.coeff_C_mul,mul_sub,mul_one,← pow_succ,Polynomial.coeff_sub,radialCoefficient,radialCoefficient]

private def bottomTerm (tests dr dz : ℕ) (a₀ : Fin (dr+1)) (e₀ : Fin (dr+3)) :
    TensorMap [CreditPatch.PhysicalTestCoefficients tests dr dz,R0,R0] [Mat tests (dr+3)] :=
  tensorMap [A,lo,hi] =>
    letTensor C : Mat tests (dr+3) := ∑ᵀ (i,e) over [A[i,a,b] as x,lo,hi] =>
      δ[a,.integer a₀.val] * δ[b,.integer 0] * δ[e,.integer e₀.val] * x *
      ((1/(hi-lo))^(a₀.val+1) * ((0-lo)^(a₀.val+1-e₀.val) * Expr.toReal (.integer ((a₀.val+1).choose e₀.val))) -
       (1/(hi-lo))^(a₀.val+2) * ((0-lo)^(a₀.val+2-e₀.val) * Expr.toReal (.integer ((a₀.val+2).choose e₀.val))));
    yieldTensors [C]

private theorem bottomTerm_eval (A : Tensor (CreditPatch.PhysicalTestCoefficients tests dr dz))
    (lo hi : ℝ) (a₀ : Fin (dr+1)) (e₀ : Fin (dr+3)) (i : Fin tests) (e : Fin (dr+3)) :
    ((bottomTerm tests dr dz a₀ e₀).eval (.cons A (.cons (fun _ => lo) (.cons (fun _ => hi) .nil)))).get
      .here (pairCoord i e) =
      if e = e₀ then coefficient A i a₀ 0 *
        (powerCoefficient lo hi (a₀.val+1) e₀.val - powerCoefficient lo hi (a₀.val+2) e₀.val)
      else 0 := by
  have scalar (x : ℝ) : (∑ _ : Coord [], x) = x := by simp [Coord]
  let F := powerCoefficient lo hi (a₀.val+1) e₀.val - powerCoefficient lo hi (a₀.val+2) e₀.val
  have value (n : ℕ) : (1/(hi-lo))^n * ((0-lo)^(n-e₀.val) * (((n.choose e₀.val : ℕ) : ℤ) : ℝ)) =
      powerCoefficient lo hi n e₀.val := by simp [powerCoefficient,one_div]
  change (∑ u : Coord [tests,dr+1,dz+1], ∑ _ : Coord [], ∑ _ : Coord [],
    gate (u 1) a₀ * gate (u 2) (0 : Fin (dz+1)) * gate e e₀ * A u *
    ((1/(hi-lo))^(a₀.val+1) * ((0-lo)^(a₀.val+1-e₀.val) * (((a₀.val+1).choose e₀.val : ℕ) : ℤ)) -
      (1/(hi-lo))^(a₀.val+2) * ((0-lo)^(a₀.val+2-e₀.val) * (((a₀.val+2).choose e₀.val : ℕ) : ℤ))) *
      gate i (u 0)) = _
  simp_rw [scalar,value,sumForms]
  change (∑ j : Fin tests, ∑ a : Fin (dr+1), ∑ b : Fin (dz+1),
    gate a a₀ * gate b 0 * gate e e₀ * A (formCoord j a b) * F * gate i j) = _
  by_cases h : e = e₀ <;> simp [gate_eq,h,ite_mul,mul_ite,coefficient,F]

private def bottomInput (p : PatchLayout P) :
    TensorMap [P] [CreditPatch.PhysicalTestCoefficients p.tests p.dr p.dz,R0,R0] :=
  p.testCoef.pairMaps ((endpoint p 0).pairMaps (endpoint p p.segments))

private def bottomRow (p : PatchLayout P) (a : Fin (p.dr+1)) :
    TensorMap [P] [Mat p.tests (p.dr+3)] :=
  sumMat (fun e => (bottomInput p).pipeMaps (bottomTerm p.tests p.dr p.dz a e)) (List.finRange (p.dr+3))

private theorem bottomRow_eval (p : PatchLayout P) (w : Tensor P) (a : Fin (p.dr+1))
    (i : Fin p.tests) (e : Fin (p.dr+3)) :
    read (bottomRow p a) w (pairCoord i e) = coefficient (p.tables w).tests i a 0 *
      (powerCoefficient (p.decode w).inner (p.decode w).outer (a.val+1) e.val -
       powerCoefficient (p.decode w).inner (p.decode w).outer (a.val+2) e.val) := by
  let Q := p.decode w
  let C (j : Fin (p.dr+3)) := coefficient (p.tables w).tests i a 0 *
    (powerCoefficient Q.inner Q.outer (a.val+1) j.val - powerCoefficient Q.inner Q.outer (a.val+2) j.val)
  have lo : (endpoint p 0).eval (.cons w .nil) = .cons (fun _ => Q.inner) .nil :=
    endpoint_eval p w (0 : Fin (p.segments+1))
  have hi : (endpoint p p.segments).eval (.cons w .nil) = .cons (fun _ => Q.outer) .nil :=
    endpoint_eval p w (Fin.last p.segments)
  have at' (j : Fin (p.dr+3)) :
      read ((bottomInput p).pipeMaps (bottomTerm p.tests p.dr p.dz a j)) w (pairCoord i e) =
      if e=j then C j else 0 := by
    change (((bottomInput p).pipeMaps (bottomTerm p.tests p.dr p.dz a j)).eval
      (.cons w .nil)).get .here (pairCoord i e) = _
    unfold bottomInput
    simp only [pipeMaps_eval,pairMaps_eval,readTuple p.testCoef,lo,hi,Tuple.append]
    exact bottomTerm_eval (p.tables w).tests Q.inner Q.outer a j i e
  unfold bottomRow
  rw [sumMat_eval]
  simp only [at',← List.ofFn_id,List.map_ofFn,List.sum_ofFn,Function.comp_apply,id_eq]
  change (∑ j, if e = j then C j else 0) = C e
  simp only [Finset.sum_ite_eq,Finset.mem_univ,ite_true]

/-- The bottom trace coefficients are evaluated directly from the test
coefficient tensor and its affine radial coordinate. -/
def bottomProjection (p : PatchLayout P) : TensorMap [P] [Mat p.tests (p.dr+3)] :=
  sumMat (bottomRow p) (List.finRange (p.dr+1))

theorem bottomProjection_eval (p : PatchLayout P) (w : Tensor P) :
    read (bottomProjection p) w =
      CreditPatch.physicalBottomCoefficients (p.tables w).geometryPatch (p.tables w).tests := by
  funext o
  let i : Fin p.tests := o 0
  let e : Fin (p.dr+3) := o 1
  have coords : pairCoord i e = o := by
    funext x
    exact Fin.cases rfl (fun y => Fin.cases rfl (fun z => z.elim0) y) x
  rw [← coords]
  unfold bottomProjection
  rw [sumMat_eval]
  simp only [bottomRow_eval,← List.ofFn_id,List.map_ofFn,List.sum_ofFn,Function.comp_apply,id_eq]
  exact (bottomCoefficient (p.tables w).geometryPatch (p.tables w).tests i e.val).symm

end
end AlpogeBuckmaster.Translation.CellReductionCredit
