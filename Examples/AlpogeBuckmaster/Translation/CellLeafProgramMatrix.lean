import Translation.CellLeafProgramData
import Translation.CellLeafBounds

namespace AlpogeBuckmaster.Translation.CellLeafProgram
open NumericalCertificates RealNode ComplexNode Breakdown Breakdown.CertCell
open Breakdown.CertCell.CellCalculus Breakdown.CellCert.CellAnalysis
open CellLeafBounds (matrixInputs scalar triple zeroCoord)
noncomputable section

/-- The matrix program evaluates the same local matrix and penalties as the
paper leaf, using the supplied coefficient evaluation at the common point. -/
theorem matrixArgs_eval (s : CellLeaf.Layout P n) (K : Fin n)
    (i : (s.mesh.cells K).resolved) (coeff : TensorMap (CoeffQuery P k) [Vec 3])
    (w : Tensor P) (q : Fin k → ℝ) (p : ℝ × ℝ) (rHat : ℝ) (C : ModeCoefficients)
    (S : Fin 3 → Fin 3 → ℂ) (V : Fin 3 → ℂ) (ε : ℝ)
    (agree : coeff.eval (.cons w (.cons (parameterTensor q)
      (.cons (scalar p.1) (.cons (scalar p.2) .nil)))) =
        .cons (triple C.curl C.strain C.velocity) .nil) :
    (matrixArgs s K i coeff).eval (pointSource w q p rHat ε S V) =
      matrixInputs (CellLeaf.decode s w K) i.val p C S V ε := by
  simp only [matrixArgs, TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval,
    matrixAt_eval, lowPenalty_eval]
  rw [show coeffArgs.eval (pointSource w q p rHat ε S V) =
    .cons w (.cons (parameterTensor q) (.cons (scalar p.1) (.cons (scalar p.2) .nil))) from rfl,
    agree]
  rfl

private theorem scalar_positive (a : Tuple Tensor [R0]) (h : allPositive [[]] a) :
    0 < a.get .here zeroCoord := by
  cases a with
  | cons out tail =>
    cases tail
    exact h.1 _

attribute [local irreducible] CellLeafBounds.matrix matrixArgs sources

/-- A checked matrix program gives positive paper residuals for arbitrary
complex test fields at every point of the same decoded cell. -/
theorem matrix_positive_of_pass (s : CellLeaf.Layout P n) (K : Fin n)
    (i : (s.mesh.cells K).resolved) (walls : TensorMap [P] [Vec 4])
    (domain : Region P [Vec k]) (coeff : TensorMap (CoeffQuery P k) [Vec 3]) (w : Tensor P)
    (pass : ∀ xs, (matrixCertificate s K i walls domain coeff).premise.Mem w xs →
      (matrixCertificate s K i walls domain coeff).conclusion.Mem w xs)
    (q : Fin k → ℝ) (hq : domain.Mem w (.cons (parameterTensor q) .nil))
    (p : ℝ × ℝ) (hp : p ∈ (CellLeafQuery.decodeBox walls w).rect) (C : ModeCoefficients)
    (agree : coeff.eval (.cons w (.cons (parameterTensor q)
      (.cons (scalar p.1) (.cons (scalar p.2) .nil)))) =
        .cons (triple C.curl C.strain C.velocity) .nil)
    (S : Fin 3 → Fin 3 → ℂ) (V : Fin 3 → ℂ) (ε : ℝ) (hε : 0 < ε) :
    0 < (CellLeafBounds.matrix.eval (matrixInputs (CellLeaf.decode s w K) i.val p C S V ε)).get .here zeroCoord := by
  obtain ⟨u,v,huv⟩ := CellLeafQuery.exists_point (CellLeafQuery.decodeBox walls w) hp
  have testMem : (matrixCertificate s K i walls domain coeff).premise.Mem w
      (sourceTests q u v ε S V) := by
    change (premise domain).Mem w (sourceTests q u v ε S V)
    exact (premise_iff domain w q u v ε S V).mpr ⟨hq,hε⟩
  have h := pass (sourceTests q u v ε S V) testMem
  change allPositive [[]] ((((sources walls).pipeMaps (matrixArgs s K i coeff)).pipeMaps
    CellLeafBounds.matrix).eval (.cons w (sourceTests q u v ε S V))) at h
  rw [TensorMap.pipeMaps_eval, TensorMap.pipeMaps_eval, sources_eval walls w q u v ε S V,
    huv, matrixArgs_eval s K i coeff w q p _ C S V ε agree] at h
  exact scalar_positive (CellLeafBounds.matrix.eval (matrixInputs (CellLeaf.decode s w K) i.val p C S V ε)) h

/-- Remove the positive slack to recover the paper matrix bound. -/
theorem matrix_le_of_pass (s : CellLeaf.Layout P n) (K : Fin n)
    (i : (s.mesh.cells K).resolved) (walls : TensorMap [P] [Vec 4])
    (domain : Region P [Vec k]) (coeff : TensorMap (CoeffQuery P k) [Vec 3]) (w : Tensor P)
    (pass : ∀ xs, (matrixCertificate s K i walls domain coeff).premise.Mem w xs →
      (matrixCertificate s K i walls domain coeff).conclusion.Mem w xs)
    (q : Fin k → ℝ) (hq : domain.Mem w (.cons (parameterTensor q) .nil))
    (p : ℝ × ℝ) (hp : p ∈ (CellLeafQuery.decodeBox walls w).rect) (C : ModeCoefficients)
    (agree : coeff.eval (.cons w (.cons (parameterTensor q)
      (.cons (scalar p.1) (.cons (scalar p.2) .nil)))) =
        .cons (triple C.curl C.strain C.velocity) .nil)
    (S : Fin 3 → Fin 3 → ℂ) (V : Fin 3 → ℂ) :
    let T := CellLeaf.decode s w K
    sesqValue (T.localMatrix i.val p) (pairVec S V) ≤ coefPairValue C S V - T.boxPenalty i.val S V := by
  apply (CellLeafBounds.matrix_iff (CellLeaf.decode s w K) i.val p C S V).mp
  intro ε hε
  exact matrix_positive_of_pass s K i walls domain coeff w pass q hq p hp C agree S V ε hε

end
end AlpogeBuckmaster.Translation.CellLeafProgram
