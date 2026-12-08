import Certificate.WeightEnclosureRatio
import Auxiliary.ShiftFrame
import Translation.WeightEnclosureFrequency
import Translation.PlaneJoins
import Batteries.Tactic.OpenPrivate

namespace AlpogeBuckmaster.Translation.WeightEnclosure
open NumericalCertificates RealNode Breakdown PlaneJoins
open TensorMap (pipeMaps_eval)
open private flagEntry_eval from Auxiliary.ShiftFrame
noncomputable section

attribute [local irreducible] Region.Mem

def modeFactor (modes : Fin m → List Label) (i : Label) (j : Fin m) : ℝ :=
  |PieceWeights.sgn ↑(modes j).toFinset i|

private theorem modeFactor_eval (modes : Fin m → List Label) (i : Label) (j : Fin m) :
    modeFactor modes i j = if activeMu modes i j then 1 else 0 := by
  unfold modeFactor PieceWeights.sgn activeMu
  by_cases h : i ∈ modes j
  · simp [h]
  · by_cases h' : -i ∈ modes j <;> simp [h,h']

private theorem muMask_eval (modes : Fin m → List Label) (i : Label) (env : Tuple Tensor Γ)
    (j : Fin m) : ((muMask modes i).eval env (vecCoord j) : ℝ) = modeFactor modes i j := by
  let row := (List.finRange m).filter (activeMu modes i)
  have count : row.count j = if activeMu modes i j then 1 else 0 := by
    cases h : activeMu modes i j with
    | true => simp [row,List.count_filter h,List.count_finRange]
    | false =>
      have miss : j ∉ row := by simp [row,h]
      simp [List.count_eq_zero_of_not_mem miss]
  unfold muMask
  change (((ShiftEnclosure.flagEntry row _).eval _ : ℤ) : ℝ) = _
  rw [flagEntry_eval _ _ _ j rfl,count,modeFactor_eval]
  split <;> norm_num

def muMass (modes : Fin m → List Label) (i : Label) (weight : Fin m → ℝ) : ℝ :=
  ∑ j, modeFactor modes i j*weight j

def muWeightedFreq (modes : Fin m → List Label) (i : Label) (weight frame : Fin m → ℝ) (P : ℝ) : ℝ :=
  ∑ j, modeFactor modes i j * |PieceWeights.frameFreq P (frame j) i| * weight j

def ratioArguments (weight frame : Fin m → ℝ) (P r ε : ℝ) : Tuple Tensor [Vec m,Vec m,R0,R0,R0] :=
  .cons (fun u => weight (u 0)) (.cons (fun u => frame (u 0))
    (.cons (fun _ => P) (.cons (fun _ => r) (.cons (fun _ => ε) .nil))))

private theorem ratioSums_eval (modes : Fin m → List Label) (i : Label)
    (weight frame : Fin m → ℝ) (P r ε : ℝ) :
    (ratioSums modes i).eval (ratioArguments weight frame P r ε) =
      .cons (fun _ => muMass modes i weight) (.cons (fun _ => muWeightedFreq modes i weight frame P)
        (.cons (fun _ => r) (.cons (fun _ => ε) .nil))) := by
  let ev := ratioArguments weight frame P r ε
  let flag := (muMask modes i).eval ev
  let total := ∑ a : Coord [m], ∑ b : Coord [m],
    (flag b : ℝ)*weight (a 0)*gate (k := .real) (a 0).val (b 0).val
  let freq := ∑ a : Coord [m], ∑ f : Coord [m], ∑ b : Coord [m], ∑ _ : Coord [],
    (flag b : ℝ)*Real.sqrt ((PieceWeights.frameFreq P (frame (f 0)) i)^2)*weight (a 0)*
    gate (k := .real) (a 0).val (f 0).val * gate (k := .real) (a 0).val (b 0).val
  change Tuple.cons (F := Tensor) (a := R0) (fun _ => total) (Tuple.cons (F := Tensor) (a := R0) (fun _ => freq)
    (.cons (fun _ => r) (.cons (fun _ => ε) .nil) : Tuple Tensor [R0,R0])) = _
  have mass : total = muMass modes i weight := by
    unfold total muMass
    simp_rw [sumVector]
    change (∑ a : Fin m, ∑ b : Fin m,
      (flag (vecCoord b) : ℝ) * weight a * gate (k := .real) a.val b.val) = _
    simp [flag,muMask_eval,gate_real_fin,mul_ite]
  have freqOK : freq = muWeightedFreq modes i weight frame P := by
    unfold freq muWeightedFreq
    simp only [show ∀ z : ℝ, (∑ _ : Coord [], z) = z from fun z => by simp [Coord], Real.sqrt_sq_eq_abs]
    simp_rw [sumVector]
    change (∑ a : Fin m, ∑ f : Fin m, ∑ b : Fin m,
      (flag (vecCoord b) : ℝ) * |PieceWeights.frameFreq P (frame f) i| * weight a *
      gate (k := .real) a.val f.val * gate (k := .real) a.val b.val) = _
    simp [flag,muMask_eval,gate_real_fin,mul_ite]
  rw [mass,freqOK]

private theorem ratioMargin_eval (m f r ε : ℝ) :
    ratioMargin.eval (.cons (fun _ => m) (.cons (fun _ => f) (.cons (fun _ => r) (.cons (fun _ => ε) .nil)))) =
      .cons (fun _ => r*f-m^2+ε) .nil := by
  change Tuple.cons (F := Tensor) (a := R0) (fun _ =>
    ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [], (r*f-m^2+ε)) .nil = _
  simp [Coord]

private theorem ratioSign_eval (w a : Fin m → ℝ) (P r ε : ℝ) :
    (ratioSignRow m).eval (ratioArguments w a P r ε) = .cons (fun _ => r+ε) .nil := by
  change Tuple.cons (F := Tensor) (a := R0) (fun _ => ∑ _ : Coord [], ∑ _ : Coord [], (r+ε)) .nil = _
  simp [Coord]

private theorem ratioSign_mem (n : ℕ) (args : TensorMap (P :: T) [Vec n,Vec n,R0,R0,R0]) (w : Tensor P)
    (xs : Tuple Tensor T) (wt a : Fin n → ℝ) (p r ε : ℝ)
    (eval : args.eval (.cons w xs) = ratioArguments wt a p r ε) :
    (ratioSign n args).Mem w xs ↔ 0 < r+ε := by
  unfold Region.Mem ratioSign
  simp only [pipeMaps_eval,eval,ratioSign_eval]
  exact ⟨fun h => h.1 (fun j => Fin.elim0 j),fun h => ⟨fun _ => h,trivial⟩⟩

theorem ratioMode_mem (modes : Fin n → List Label) (i : Label)
    (args : TensorMap (P :: T) [Vec n,Vec n,R0,R0,R0]) (w : Tensor P)
    (xs : Tuple Tensor T) (wt a : Fin n → ℝ) (p r ε : ℝ)
    (eval : args.eval (.cons w xs) = ratioArguments wt a p r ε) :
    (ratioMode modes i args).Mem w xs ↔ 0 < r*muWeightedFreq modes i wt a p-(muMass modes i wt)^2+ε := by
  unfold Region.Mem ratioMode
  simp only [pipeMaps_eval,eval,ratioSums_eval,ratioMargin_eval]
  exact ⟨fun h => h.1 (fun j => Fin.elim0 j),fun h => ⟨fun _ => h,trivial⟩⟩

private theorem ratioList_mem (modes : Fin n → List Label) (args : TensorMap (P :: T) [Vec n,Vec n,R0,R0,R0])
    (w : Tensor P) (xs : Tuple Tensor T) (wt a : Fin n → ℝ) (p r ε : ℝ)
    (eval : args.eval (.cons w xs) = ratioArguments wt a p r ε) (labels : List Label) :
    ((labels.map fun i => ratioMode modes i args).foldr Region.inter (ratioSign n args)).Mem w xs ↔
      (0 < r+ε) ∧ ∀ i ∈ labels, 0 < r*muWeightedFreq modes i wt a p-(muMass modes i wt)^2+ε := by
  induction labels with
  | nil => simp [List.foldr_nil,ratioSign_mem _ _ _ _ _ _ _ _ _ eval]
  | cons i labels ih =>
    simp only [List.map_cons,List.foldr_cons,Region.inter_mem,ratioMode_mem _ _ _ _ _ _ _ _ _ _ eval,
      ih,List.forall_mem_cons]
    tauto

private theorem modeFactor_outside (modes : Fin n → List Label) (i : Label)
    (outside : i ∉ muSupport modes) (j : Fin n) : modeFactor modes i j = 0 := by
  have h : ¬(i ∈ modes j ∨ -i ∈ modes j) := by
    intro inside
    apply outside
    unfold muSupport
    apply List.mem_flatMap.mpr
    refine ⟨j,List.mem_finRange j,?_⟩
    rcases inside with same|opp
    · exact List.mem_append_left _ same
    · apply List.mem_append_right
      exact List.mem_map.mpr ⟨-i,opp,neg_neg _⟩
  simp [modeFactor_eval,activeMu,h]

/-- A finite program checks every possible signed mode, and checks the ratio
sign even if no mode can contribute. -/
theorem ratioChecks_mem (modes : Fin n → List Label) (args : TensorMap (P :: T) [Vec n,Vec n,R0,R0,R0])
    (w : Tensor P) (xs : Tuple Tensor T) (wt a : Fin n → ℝ) (p r ε : ℝ)
    (he : 0 < ε) (eval : args.eval (.cons w xs) = ratioArguments wt a p r ε) :
    (ratioChecks modes args).Mem w xs ↔
      (0 < r+ε) ∧ ∀ i, 0 < r*muWeightedFreq modes i wt a p-(muMass modes i wt)^2+ε := by
  unfold ratioChecks
  rw [ratioList_mem _ _ _ _ _ _ _ _ _ eval]
  constructor
  · rintro ⟨hr,h⟩
    refine ⟨hr,fun i => ?_⟩
    by_cases hi : i ∈ muSupport modes
    · exact h i hi
    · simpa [muMass,muWeightedFreq,modeFactor_outside modes i hi] using he
  · exact fun ⟨hr,h⟩ => ⟨hr,fun i _ => h i⟩

end
end AlpogeBuckmaster.Translation.WeightEnclosure
