import Certificate.CellLeafCandidate
import Translation.CellBoxReplay
import Translation.CellLeafProgramMatrix
import Translation.CellLeafProgramPointwise
import Translation.CellLeafScalarProgram
import Translation.CellLeafValues

namespace AlpogeBuckmaster.Translation.CellLeaf
open NumericalCertificates RealNode CellLeafProgram
open Breakdown.CertCell Breakdown.CertCell.CellCalculus Breakdown.CellCert.CellAnalysis
open private member_of_fold from Auxiliary.CellMesh

noncomputable section

variable {P : TensorTy} {n k : ℕ}

/-- A passing candidate supplies the four original programs on the same test tuple. -/
theorem mode_pass (s : Layout P n) (domain : Region P [Vec k]) (source : CandidateSources s k)
    (w : Tensor P) (pass : ∀ xs, (certificate s domain source).premise.Mem w xs →
      (certificate s domain source).conclusion.Mem w xs)
    (K : Fin n) (i : (s.mesh.cells K).resolved) (xs : Tuple Tensor (Tests k))
    (hx : (premise domain).Mem w xs) :
    (staticCheck s k K i).Mem w xs ∧ (scalarCheck s source K i).Mem w xs ∧
      (matrixCertificate s K i (source.walls K) domain (source.lower K i)).conclusion.Mem w xs ∧
      (pointwiseCertificate s K i (source.walls K) domain (source.charges K i)).conclusion.Mem w xs := by
  have selected : modeCheck s domain source K i ∈ candidateChecks s domain source :=
    List.mem_flatMap.mpr ⟨K, List.mem_finRange K,
      List.mem_map_of_mem (CellBoxReplay.mem_labelList _ i)⟩
  have passed := member_of_fold (candidateChecks s domain source) _ w xs
    (pass xs hx) _ selected
  simpa only [modeCheck, Region.inter_mem] using passed

private theorem staticCheck_mem (s : Layout P n) (K : Fin n) (i : (s.mesh.cells K).resolved)
    (w : Tensor P) (q : Fin k → ℝ) (u v ε : ℝ)
    (S : Fin 3 → Fin 3 → ℂ) (V : Fin 3 → ℂ) :
    (staticCheck s k K i).Mem w (sourceTests q u v ε S V) ↔
      allPositive [[],[],[12,12,(s.field K i).dr+1,(s.field K i).dz+1]]
        ((scalarStaticProgram s K i).eval (scalarStaticArgs w ε)) := by
  simp only [Region.Mem, staticCheck, TensorMap.pipeMaps_eval]
  rfl

private theorem scalarCheck_mem (s : Layout P n) (source : CandidateSources s k)
    (K : Fin n) (i : (s.mesh.cells K).resolved) (w : Tensor P)
    (q : Fin k → ℝ) (u v ε : ℝ) (S : Fin 3 → Fin 3 → ℂ) (V : Fin 3 → ℂ) :
    (scalarCheck s source K i).Mem w (sourceTests q u v ε S V) ↔
      allPositive [[],[],[],[],[]]
        ((scalarProgram s K i (source.walls K) (source.hessian K i) (source.charges K i)).eval
          (scalarProgramArgs w (parameterTensor q) u v ε)) := by
  simp only [Region.Mem, scalarCheck, TensorMap.pipeMaps_eval]
  rfl

/-- The finite queries agree with the physical coefficient and charge fields on this cell. -/
structure SourceAgreement (s : Layout P n) (source : CandidateSources s k) (w : Tensor P)
    (q : Fin k → ℝ) (K : Fin n) (coef : CellMesh.Key → ℝ × ℝ → ModeCoefficients)
    (ch : ModeCharges) : Prop where
  hessian : ∀ (i : (s.mesh.cells K).resolved) p, p ∈ (CellLeafQuery.decodeBox (source.walls K) w).rect →
    let c := ((source.hessian K i).eval (scalarCoefficientArgs w (parameterTensor q) p)).get .here
    c (vecCoord 0) = (coef i p).hess ∧ c (vecCoord 1) = (coef i p).curlHess
  lower : ∀ (i : (s.mesh.cells K).resolved) p, p ∈ (CellLeafQuery.decodeBox (source.walls K) w).rect →
    (source.lower K i).eval (scalarCoefficientArgs w (parameterTensor q) p) =
      .cons (CellLeafBounds.triple (coef i p).curl (coef i p).strain (coef i p).velocity) .nil
  charges : ∀ (i : (s.mesh.cells K).resolved) p, p ∈ (CellLeafQuery.decodeBox (source.walls K) w).rect →
    (source.charges K i).eval (scalarChargeArgs w p) =
      .cons (CellLeafBounds.charges (ch.curl i p) (ch.product i p) (ch.gradient i p) (ch.length i p)) .nil

attribute [local irreducible] allPositive floorSigns margins scalarProgram scalarStaticProgram
  CellLeafBounds.matrix CellLeafBounds.pointwise Region.Mem

/-- A passing packed candidate supplies the physical leaf checks at each admitted parameter. -/
theorem checks_of_pass (s : Layout P n) (domain : Region P [Vec k]) (source : CandidateSources s k)
    (w : Tensor P) (pass : ∀ xs, (certificate s domain source).premise.Mem w xs →
      (certificate s domain source).conclusion.Mem w xs)
    (q : Fin k → ℝ) (hq : domain.Mem w (.cons (parameterTensor q) .nil)) (K : Fin n)
    (coef : CellMesh.Key → ℝ × ℝ → ModeCoefficients) (ch : ModeCharges)
    (agree : SourceAgreement s source w q K coef ch) :
    Checks s w K (CellLeafQuery.decodeBox (source.walls K) w) coef ch := by
  have tested (i : (s.mesh.cells K).resolved) (u v ε : ℝ) (hε : 0 < ε) :=
    mode_pass s domain source w pass K i (sourceTests q u v ε 0 0)
      ((premise_iff domain w q u v ε 0 0).2 ⟨hq,hε⟩)
  have static (i : (s.mesh.cells K).resolved) :=
    scalarStaticProgram_checks s K i w fun ε hε =>
      (staticCheck_mem s K i w q 0 0 ε 0 0).1 (tested i 0 0 ε hε).1
  have physical (i : (s.mesh.cells K).resolved) (u v ε : ℝ) (hε : 0 < ε) :=
    (scalarCheck_mem s source K i w q u v ε 0 0).1 (tested i u v ε hε).2.1
  refine ⟨fun i hi => (static ⟨i,hi⟩).1, ?_, fun i => (static i).2, ?_, ?_⟩
  · intro i hi p hp
    let j : (s.mesh.cells K).resolved := ⟨i,hi⟩
    have chargeSlots : let c := ((source.charges K j).eval (scalarChargeArgs w p)).get .here
        c (vecCoord 1) = ch.product i p ∧ c (vecCoord 2) = ch.gradient i p ∧
          c (vecCoord 3) = ch.length i p := by
      dsimp only
      rw [agree.charges j p hp]
      exact ⟨rfl,rfl,rfl⟩
    unfold MarginPass
    exact scalarProgram_checks s K j (source.walls K) (source.hessian K j) (source.charges K j) w
      (parameterTensor q) p hp (coef i p) ch (agree.hessian j p hp) chargeSlots (physical j)
  · intro i hi p hp S V ε hε
    let j : (s.mesh.cells K).resolved := ⟨i,hi⟩
    exact matrix_positive_of_pass s K j (source.walls K) domain (source.lower K j) w
      (fun xs hx => (mode_pass s domain source w pass K j xs hx).2.2.1) q hq p hp
      (coef i p) (agree.lower j p hp) S V ε hε
  · intro i hi p hp offAxis S V ε hε
    let j : (s.mesh.cells K).resolved := ⟨i,hi⟩
    exact pointwise_positive_of_pass s K j (source.walls K) domain (source.charges K j) w
      (fun xs hx => (mode_pass s domain source w pass K j xs hx).2.2.2) q hq p hp offAxis
      ch (agree.charges j p hp) S V ε hε

end
end AlpogeBuckmaster.Translation.CellLeaf
