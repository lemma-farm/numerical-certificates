import Auxiliary.OffsetParameters
import Certificate.Offset
import PaperDefinitions

namespace AlpogeBuckmaster.Translation.Offset
open NumericalCertificates RealNode Breakdown Breakdown.CellReduction.Instantiation
open private gate gate_eq from Auxiliary.StiffNorm
open private flag from Auxiliary.ParameterDomain
open private withInputs inputRefs liftRefs withBound withVars restrictIndex scalarSlot from NumericalCertificates.DSL
noncomputable section

private def tripleCoord (a b c : Fin k) : Coord [k,k,k] := Fin.cases a (pairCoord b c)

private theorem sumCubes (f : Coord [k,k,k] → ℝ) :
    ∑ u, f u = ∑ a : Fin k, ∑ b : Fin k, ∑ c : Fin k, f (tripleCoord a b c) := by
  let e : Fin k × Coord [k,k] ≃ Coord [k,k,k] :=
    { toFun := fun ⟨a, u⟩ => Fin.cases a u
      invFun := fun u => ⟨u 0, fun j => u j.succ⟩
      left_inv := fun _ => rfl
      right_inv := fun u => by funext i; exact Fin.cases rfl (fun _ => rfl) i }
  rw [← e.sum_comp, Fintype.sum_prod_type]
  simp_rw [sumMatrix]
  rfl

private def upperGate (i l : Fin k) : ℝ :=
  ((if ((l.val : ℤ) - i.val) / ((k : ℤ) + 1) = 0 then 1 else 0 : ℤ) : ℝ)

private theorem upperGate_eq (i l : Fin k) : upperGate i l = if i ≤ l then 1 else 0 := by
  by_cases h : i ≤ l
  · have hd : ((l.val : ℤ) - i.val) / ((k : ℤ) + 1) = 0 :=
      Int.ediv_eq_zero_of_lt (by omega) (by omega)
    simp [upperGate, hd, h]
  · have hd : ((l.val : ℤ) - i.val) / ((k : ℤ) + 1) < 0 :=
      Int.ediv_neg_of_neg_of_pos (by omega) (by omega)
    simp [upperGate, ne_of_lt hd, h]

def sumArguments (d : ExtendedCertificateData k) (O : OffsetExpansionEntry k) :
    Tuple Tensor [Flags k, Vec k, Vec k, R0, Vec k, Vec k, Mat k k, Mat k k, Cubes k, Cubes k, R0, Vec k] :=
  .cons (fun u => flag d.adjointSet (u 0))
    (.cons (fun u => d.radius (u 0)) (.cons (fun u => d.scale (u 0)) (.cons (fun _ => d.stiffRadius)
      (.cons (fun u => O.offsetCentre (u 0)) (.cons (fun u => O.centreErr (u 0))
        (.cons (fun u => O.offsetLinear (u 0) (u 1)) (.cons (fun u => O.linearErr (u 0) (u 1))
          (.cons (fun u => O.offsetQuad (u 0) (u 1) (u 2)) (.cons (fun u => O.quadErr (u 0) (u 1) (u 2))
            (.cons (fun _ => O.farDefect) (.cons (fun u => O.farAdjoint (u 0)) .nil)))))))))))

private def rho (d : ExtendedCertificateData k) (i : Fin k) : ℝ :=
  ∑ u : Coord [k], ∑ v : Coord [k], ∑ w : Coord [k], ∑ _ : Coord [],
    let a := ((if flag d.adjointSet (u 0) = 0 then 1 else 0 : ℤ) : ℝ)
    ((1 - a) * d.radius (v 0) + a * (Real.sqrt (d.stiffRadius ^ 2) / Real.sqrt (d.scale (w 0) ^ 2))) *
      gate i (u 0) * gate i (v 0) * gate i (w 0)

private theorem rho_eq (d : ExtendedCertificateData k) (i : Fin k) : rho d i = coordRadius d i := by
  dsimp only [rho]
  simp_rw [sumVector]
  change (∑ u : Fin k, ∑ v : Fin k, ∑ w : Fin k, ∑ _ : Coord [],
    let a := ((if flag d.adjointSet u = 0 then 1 else 0 : ℤ) : ℝ)
    ((1 - a) * d.radius v + a * (Real.sqrt (d.stiffRadius ^ 2) / Real.sqrt (d.scale w ^ 2))) *
      gate i u * gate i v * gate i w) = _
  by_cases h : i ∈ d.adjointSet <;>
    simp [Coord, gate_eq, mul_ite, coordRadius, flag, h, Real.sqrt_sq_eq_abs]

private def linearSum (d : ExtendedCertificateData k) (O : OffsetExpansionEntry k) (j : Fin k) : ℝ :=
  ∑ u : Coord [k,k], ∑ v : Coord [k], ∑ w : Coord [k,k], ∑ x : Coord [k],
    (Real.sqrt ((O.offsetLinear (u 0) (u 1) - gate (u 1) j * d.scale (v 0)) ^ 2) +
      O.linearErr (w 0) (w 1)) * rho d (x 0) *
      gate j (u 0) * gate j (v 0) * gate j (w 0) * gate (u 1) (w 1) * gate (u 1) (x 0)

private theorem linearSum_eq (d : ExtendedCertificateData k) (O : OffsetExpansionEntry k) (j : Fin k) :
    linearSum d O j =
      ∑ i, (|O.offsetLinear j i - (if i = j then d.scale j else 0)| + O.linearErr j i) * coordRadius d i := by
  dsimp only [linearSum]
  simp_rw [sumMatrix, sumVector]
  change (∑ a : Fin k, ∑ i : Fin k, ∑ b : Fin k, ∑ c : Fin k, ∑ l : Fin k, ∑ h : Fin k,
    (Real.sqrt ((O.offsetLinear a i - gate i j * d.scale b) ^ 2) + O.linearErr c l) * rho d h *
      gate j a * gate j b * gate j c * gate i l * gate i h) = _
  simp [gate_eq, mul_ite, ite_mul, Finset.sum_ite_irrel, Real.sqrt_sq_eq_abs, rho_eq]

private def quadSum (d : ExtendedCertificateData k) (O : OffsetExpansionEntry k) (j : Fin k) : ℝ :=
  ∑ u : Coord [k,k,k], ∑ v : Coord [k,k,k], ∑ w : Coord [k], ∑ x : Coord [k],
    upperGate (u 1) (u 2) * (Real.sqrt (O.offsetQuad (u 0) (u 1) (u 2) ^ 2) + O.quadErr (v 0) (v 1) (v 2)) *
      rho d (w 0) * rho d (x 0) * gate j (u 0) * gate j (v 0) *
      gate (u 1) (v 1) * gate (u 2) (v 2) * gate (u 1) (w 0) * gate (u 2) (x 0)

private theorem quadSum_eq (d : ExtendedCertificateData k) (O : OffsetExpansionEntry k) (j : Fin k) :
    quadSum d O j =
      ∑ i, ∑ l ∈ Finset.Ici i, (|O.offsetQuad j i l| + O.quadErr j i l) * coordRadius d i * coordRadius d l := by
  dsimp only [quadSum]
  simp_rw [sumCubes, sumVector]
  change (∑ a : Fin k, ∑ i : Fin k, ∑ l : Fin k, ∑ b : Fin k, ∑ h : Fin k, ∑ v : Fin k,
    ∑ u : Fin k, ∑ x : Fin k,
    upperGate i l * (Real.sqrt (O.offsetQuad a i l ^ 2) + O.quadErr b h v) *
      rho d u * rho d x * gate j a * gate j b *
        gate i h * gate l v * gate i u * gate l x) = _
  have ici (i : Fin k) : Finset.Ici i = Finset.univ.filter (fun l => i ≤ l) := by
    ext l
    simp
  simp [gate_eq, mul_ite, ite_mul, Finset.sum_ite_irrel, Real.sqrt_sq_eq_abs, rho_eq,
    upperGate_eq, ici, Finset.sum_filter]

/-- The executable charge uses each upper-triangular coefficient exactly once. -/
theorem offsetSum_eval (d : ExtendedCertificateData k) (O : OffsetExpansionEntry k) (j : Fin k) :
    ((sum k).eval (sumArguments d O)).get .here (vecCoord j) = offsetSum d O j := by
  simp only [sum, sumArguments, withInputs, inputRefs, liftRefs, withBound, withVars, restrictIndex,
    scalarSlot, TensorMap.eval, selectTensors, Tuple.get]
  change (∑ u : Coord [k], ∑ v : Coord [k], ∑ l : Coord [k], ∑ q : Coord [k],
    ∑ _ : Coord [], ∑ a : Coord [k],
    (Real.sqrt (O.offsetCentre (u 0) ^ 2) + O.centreErr (v 0) + linearSum d O (l 0) +
      quadSum d O (q 0) + O.farDefect * O.farAdjoint (a 0)) *
      gate j (u 0) * gate j (v 0) * gate j (l 0) * gate j (q 0) * gate j (a 0)) = _
  simp_rw [sumVector]
  change (∑ u : Fin k, ∑ v : Fin k, ∑ l : Fin k, ∑ q : Fin k, ∑ _ : Coord [], ∑ a : Fin k,
    (Real.sqrt (O.offsetCentre u ^ 2) + O.centreErr v + linearSum d O l + quadSum d O q +
      O.farDefect * O.farAdjoint a) * gate j u * gate j v * gate j l * gate j q * gate j a) = _
  simp [Coord, gate_eq, mul_ite, Real.sqrt_sq_eq_abs, linearSum_eq, quadSum_eq, offsetSum]

end
end AlpogeBuckmaster.Translation.Offset
