import Certificate.WeightEnclosureFrequency
import Translation.ShiftDomain

namespace AlpogeBuckmaster.Translation.WeightEnclosure
open NumericalCertificates RealNode Breakdown
noncomputable section

attribute [local irreducible] Region.Mem

private def origin : Coord [] := fun j => Fin.elim0 j

theorem modeFrequency_eval (period frame : Slot Γ R0) (i : Label) (env : Tuple Tensor Γ)
    (hp : env.get period = fun _ => P) (ha : env.get frame = fun _ => a)
    (u : Coord []) :
    (modeFrequency period frame i).eval env u = PieceWeights.frameFreq P a i := by
  change (∑ x : Coord [], ∑ y : Coord [],
    (2 * Real.pi * (i.1 : ℝ) / env.get period x + env.get frame y * (i.2 : ℝ))) = _
  simp [hp, ha, PieceWeights.frameFreq, Coord]

private theorem modeFrequencyCheck_mem (args : TensorMap (P :: T) [R0,R0]) (w : Tensor P)
    (tests : Tuple Tensor T) (i : Label) (p a : ℝ)
    (eval : args.eval (.cons w tests) = .cons (fun _ => p) (.cons (fun _ => a) .nil)) :
    (modeFrequencyCheck args i).Mem w tests ↔ 0 < PieceWeights.frameFreq p a i := by
  unfold Region.Mem modeFrequencyCheck
  simp only [TensorMap.pipeMaps_eval, eval]
  let env : Tuple Tensor [R0,R0] := .cons (fun _ => p) (.cons (fun _ => a) .nil)
  have row (u : Coord []) :
      (modeFrequency .here (.next .here) i).eval env u = PieceWeights.frameFreq p a i :=
    modeFrequency_eval (.here : Slot [R0,R0] R0) (.next .here) i env rfl rfl u
  change (∀ u, 0 < (modeFrequency .here (.next .here) i).eval env u) ∧ True ↔ _
  simp only [row, and_true]
  exact ⟨fun h => h origin, fun h _ => h⟩

private theorem listFrequencies (args : TensorMap (P :: T) [R0,R0]) (w : Tensor P)
    (tests : Tuple Tensor T) (p a : ℝ)
    (eval : args.eval (.cons w tests) = .cons (fun _ => p) (.cons (fun _ => a) .nil))
    (modes : List Label) :
    ((modes.map (modeFrequencyCheck args)).foldr Region.inter ⟨[],.ret .nil⟩).Mem w tests ↔
      ∀ i ∈ modes, 0 < PieceWeights.frameFreq p a i := by
  induction modes with
  | nil =>
    unfold Region.Mem
    change True ↔ _
    simp
  | cons i modes ih =>
    simp only [List.map_cons,List.foldr_cons,Region.inter_mem,List.forall_mem_cons,ih,
      modeFrequencyCheck_mem args w tests i p a eval]

private theorem finite_oneSided (modes : Finset Label) (f : Label → ℝ) :
    (∀ i ∈ modes, 0 < f i) ↔ ∃ Ω > 0, ∀ i ∈ modes, Ω ≤ f i := by
  constructor
  · intro all
    rcases modes.eq_empty_or_nonempty with empty|nonempty
    · exact ⟨1,zero_lt_one,by simp [empty]⟩
    · obtain ⟨i,hi,least⟩ := modes.exists_min_image f nonempty
      exact ⟨f i,all i hi,least⟩
  · rintro ⟨Ω,hΩ,lower⟩ i hi
    exact hΩ.trans_le (lower i hi)

/-- A frequency region recovers the paper's precise, modewise one-sided condition,
including the empty mode set. -/
theorem oneSidedCheck_mem (args : TensorMap (P :: T) [R0,R0]) (w : Tensor P)
    (tests : Tuple Tensor T) (modes : List Label) (p a : ℝ)
    (eval : args.eval (.cons w tests) = .cons (fun _ => p) (.cons (fun _ => a) .nil)) :
    (oneSidedCheck args modes).Mem w tests ↔
      ∃ Ω > 0, ∀ i ∈ modes.toFinset, Ω ≤ PieceWeights.frameFreq p a i := by
  unfold oneSidedCheck
  rw [listFrequencies args w tests p a eval]
  simpa only [List.mem_toFinset] using finite_oneSided modes.toFinset (PieceWeights.frameFreq p a)

def framePeriodAt (s : ShiftEnclosure.Layout)
    (args : TensorMap [ShiftEnclosure.Data s,Vec s.chart.parameters] [R0,R0])
    (w : Tensor (ShiftEnclosure.Data s)) (q : Fin s.chart.parameters → ℝ) : ℝ × ℝ :=
  let b := args.eval (.cons w (.cons (fun u => q (u 0)) .nil))
  (b.get .here origin, b.get (.next .here) origin)

private theorem scalar_const (u : Coord []) : u = origin := by
  funext i
  exact Fin.elim0 i

private theorem period_tuple (b : Tuple Tensor [R0,R0]) :
    b = .cons (fun _ => b.get .here origin) (.cons (fun _ => b.get (.next .here) origin) .nil) := by
  cases b with | cons p b =>
  cases b with | cons a b =>
  cases b
  have hP : p = fun _ => p origin := funext fun u => congrArg p (scalar_const u)
  have hA : a = fun _ => a origin := funext fun u => congrArg a (scalar_const u)
  exact congrArg₂ (fun p a => .cons p (.cons a .nil) : Tensor R0 → Tensor R0 → Tuple Tensor [R0,R0]) hP hA

/-- Passing each projected one-sided test recovers the positive frequency
margin at every admissible paper parameter. -/
theorem projected_oneSided (s : ShiftEnclosure.Layout) (v : (ShiftEnclosure.certificate s).witness)
    (d : ExtendedCertificateData s.chart.parameters)
    (args : TensorMap [ShiftEnclosure.Data s,Vec s.chart.parameters] [R0,R0]) (modes : List Label)
    (pass : ∀ z : Tensor (Vec s.chart.parameters),
      (projectedFrequencyCheck s args modes).Mem v.val (.cons z .nil)) :
    ∀ q ∈ (ShiftEnclosure.withParameters s v.val d).params,
      let result := framePeriodAt s args v.val q
      ∃ Ω > 0, ∀ i ∈ modes.toFinset, Ω ≤ PieceWeights.frameFreq result.1 result.2 i := by
  intro q hq
  have admissible : q ∈ Parameters.domain (ShiftEnclosure.adjoints s)
      (fun i => ShiftEnclosure.packedEntry v.val (ShiftEnclosure.offRadius s) i.val)
      (fun i => ShiftEnclosure.packedEntry v.val (ShiftEnclosure.offScale s) i.val)
      (ShiftEnclosure.packedEntry v.val 0 ScalarField.stiffRadius.column) := hq
  rw [← ShiftEnclosure.range_projectSeed s v] at admissible
  obtain ⟨z,hz⟩ := admissible
  let seed : Tensor (Vec s.chart.parameters) := fun u => z (u 0)
  let query := (ShiftEnclosure.projectSeed s).eval (.cons v.val (.cons seed .nil))
  have hquery : query = .cons (fun u => q (u 0)) .nil := by
    have ht (t : Tuple Tensor [Vec s.chart.parameters]) : t = .cons (t.get .here) .nil := by
      cases t with | cons f tail => cases tail; rfl
    rw [ht query]
    congr 1
    funext u
    have coord : vecCoord (u 0) = u := by funext i; exact Fin.cases rfl (fun j => Fin.elim0 j) i
    exact (congrArg (query.get .here) coord).symm.trans (congrFun hz (u 0))
  have translated : ((projectFrequencyArgs s).pipeMaps args).eval (.cons v.val (.cons seed .nil)) =
      .cons (fun _ => (framePeriodAt s args v.val q).1)
        (.cons (fun _ => (framePeriodAt s args v.val q).2) .nil) := by
    rw [TensorMap.pipeMaps_eval, projectFrequencyArgs, TensorMap.pairMaps_eval]
    change args.eval (.cons v.val query) = _
    rw [hquery]
    exact period_tuple _
  exact (oneSidedCheck_mem _ _ _ modes _ _ translated).1 (pass seed)

end
end AlpogeBuckmaster.Translation.WeightEnclosure
