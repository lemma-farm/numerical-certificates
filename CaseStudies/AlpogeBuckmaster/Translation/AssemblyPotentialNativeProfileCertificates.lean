import Translation.AssemblyPotentialNativeProfileChecks
import Translation.AssemblyPotentialNativeNormal
import Translation.AssemblyGammaNativeTensor

namespace AlpogeBuckmaster.Translation.AssemblyPotential
open NumericalCertificates RealNode ComplexNode
open AssemblyGamma
open TreeCandidate.Program (read)
open private appendSlack from Certificate.EntryChargeTableChecks
open private appendSlack_eval normalZero_eval from Translation.AssemblyPotentialNativeNormal
noncomputable section

/-- The coefficient equality test compares one fixed entry of each view.
The shared seed supplies a positive slack, which must work for all slacks. -/
def coefficientEqualityCertificate (left right : TensorMap [P] [CVec n]) (i : Fin n) :
    Certificate P [R0] where
  premise := ⟨[[]], .ret (.cons (.next .here) .nil)⟩
  conclusion := ⟨[[]], (appendSlack ((NativeTensor.entry left (vecCoord i)).pairMaps
    (NativeTensor.entry right (vecCoord i)))).pipeMaps normalZero⟩

private theorem scalarEntry_tuple (a : TensorMap [P] [CVec n]) (w : Tensor P) (i : Fin n) :
    (NativeTensor.entry a (vecCoord i)).eval (.cons w .nil) =
      .cons (fun _ => TreeCandidate.Program.read (A := CVec n) a w (vecCoord i)) .nil := by
  let out := (NativeTensor.entry a (vecCoord i)).eval (.cons w .nil)
  have single : out = .cons (out.get .here) .nil := by
    cases out with | cons a tail => cases tail; rfl
  rw [show (NativeTensor.entry a (vecCoord i)).eval (.cons w .nil) = out from rfl, single]
  congr 1
  funext o
  have ho : o = CellReductionCredit.scalarCoord := funext fun i => Fin.elim0 i
  rw [ho]
  exact NativeTensor.entry_eval a (vecCoord i) w

theorem coefficientEqualityCertificate_eval (left right : TensorMap [P] [CVec n])
    (w : Tensor P) (i : Fin n) (ε : ℝ) :
    (coefficientEqualityCertificate left right i).conclusion.residuals.eval
      (.cons w (.cons (fun _ => ε) .nil)) =
      .cons (fun _ => ε - ‖read left w (vecCoord i) - read right w (vecCoord i)‖ ^ 2) .nil := by
  simp only [coefficientEqualityCertificate, TensorMap.pipeMaps_eval, appendSlack_eval,
    TensorMap.pairMaps_eval, scalarEntry_tuple, Tuple.append, normalZero_eval]

theorem coefficientEquality_of_pass (left right : TensorMap [P] [CVec n])
    (w : Tensor P) (i : Fin n)
    (test : IncludedAt w (coefficientEqualityCertificate left right i).premise
      (coefficientEqualityCertificate left right i).conclusion) :
    read left w (vecCoord i) = read right w (vecCoord i) := by
  classical
  by_contra h
  let ε := ‖read left w (vecCoord i) - read right w (vecCoord i)‖ ^ 2
  have pos : 0 < ε := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h)) _
  let xs : Tuple Tensor [R0] := .cons (fun _ => ε) .nil
  have pre : (coefficientEqualityCertificate left right i).premise.Mem w xs :=
    ⟨fun _ => pos, trivial⟩
  have result := test xs pre
  change allPositive [[]] ((coefficientEqualityCertificate left right i).conclusion.residuals.eval
    (.cons w (.cons (fun _ => ε) .nil))) at result
  rw [coefficientEqualityCertificate_eval] at result
  have checked := result.1 (fun i => Fin.elim0 i)
  change 0 < ε - ε at checked
  exact (lt_irrefl (0 : ℝ) (by simpa only [sub_self] using checked)).elim

/-- The fixed input dimensions can include zero padding. Only the finite
support of either polynomial needs to occur in the indexed coefficient table. -/
theorem coefficientChecks_of_fixed_pass (left right : TensorMap [P] [CVec n])
    (w : Tensor P) (F G : Poly) (exponent : Fin n → Fin 2 →₀ ℕ)
    (covers : ∀ a ∈ F.support ∪ G.support, ∃ i, exponent i = a)
    (left_at : ∀ i, read left w (vecCoord i) = F.coeff (exponent i))
    (right_at : ∀ i, read right w (vecCoord i) = G.coeff (exponent i))
    (test : ∀ i, let c := coefficientEqualityCertificate left right i
      IncludedAt w c.premise c.conclusion) : CoefficientChecks F G := by
  unfold CoefficientChecks
  apply weakMargins_of_nonneg
  intro a
  obtain ⟨i, hi⟩ := covers a.val a.property
  have h := coefficientEquality_of_pass left right w i (test i)
  rw [left_at i, right_at i, hi] at h
  simp [h]

end
end AlpogeBuckmaster.Translation.AssemblyPotential
