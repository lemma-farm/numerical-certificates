import Translation.CellBoxReplayData
import Translation.CellBoxReplayResiduals
import Translation.CellBoxReplayDomain
import Batteries.Tactic.OpenPrivate

namespace AlpogeBuckmaster.Translation.CellBoxReplay

open NumericalCertificates Breakdown.CertCell CellCalculus
open Breakdown.CellCert.CellAnalysis
open RealNode
open ModeCover (scalarArgs)
open private member_of_fold from Auxiliary.CellMesh

noncomputable section

variable {n : ℕ} {mesh : CellMesh.Layout n} {P : TensorTy}

private theorem single_eta (x : Tuple Tensor [Q]) : x = .cons (x.get .here) .nil := by
  cases x with | cons a t => cases t; rfl

private theorem scalar_eta (x : Tuple Tensor [R0]) : x = scalarArgs [scalarValue (x.get .here)] := by
  calc
    x = .cons (x.get .here) .nil := single_eta x
    _ = scalarArgs [scalarValue (x.get .here)] := by
      have eq (u : Coord []) : u = (fun i => Fin.elim0 i) := by funext i; exact Fin.elim0 i
      congr 1
      funext u
      exact congrArg (x.get .here) (eq u)

theorem Layout.constants_eval (s : Layout P mesh) (w : Tensor P) (K : Fin n) :
    (s.constants K).eval (.cons w .nil) = .cons (constantVector (s.decode w K)) .nil := by
  rw [single_eta ((s.constants K).eval (.cons w .nil))]
  change Tuple.cons (F := Tensor) (a := Vec 4) (s.constantsAt w K) .nil = _
  congr 1
  funext o
  have ho : vecCoord (o 0) = o := by
    funext j
    exact Fin.cases rfl (fun i => Fin.elim0 i) j
  have atIndex (i : Fin 4) : s.constantsAt w K (vecCoord i) =
      constantVector (s.decode w K) (vecCoord i) := by
    fin_cases i <;> rfl
  rw [← ho]
  exact atIndex (o 0)

theorem Layout.rowMap_eval (s : Layout P mesh) (w : Tensor P) (K : Fin n) (ι : CellMesh.Key) :
    (s.rowMap K ι).eval (.cons w .nil) = scalarArgs [(s.decode w K).rowWeight ι] :=
  scalar_eta _

theorem Layout.rowWeight_zero (s : Layout P mesh) (w : Tensor P) (K : Fin n) (ι : CellMesh.Key)
    (hi : ι ∉ (mesh.cells K).tested) : (s.decode w K).rowWeight ι = 0 := by
  simp only [Layout.decode, Layout.rowMap, dite_eq_right hi]
  rfl

theorem mem_labelList (I : Finset CellMesh.Key) (ι : I) : ι ∈ labelList I := by
  have hi : ι.val ∈ keyList I := (Finset.mem_sort (α := ℤ ×ₗ ℤ) (· ≤ ·)).2 ι.property
  exact List.mem_map.mpr ⟨⟨ι.val,hi⟩, List.mem_attach _ _, Subtype.ext rfl⟩

private theorem static_eval (f : TensorMap [P] out) (w : Tensor P) (ε : ℝ) (p : ℝ × ℝ) :
    (static f).eval (.cons w (testArgs ε p)) = f.eval (.cons w .nil) := by
  rw [static, TensorMap.pipeMaps_eval]
  rfl

private theorem slack_eval (w : Tensor P) (ε : ℝ) (p : ℝ × ℝ) :
    slack.eval (.cons w (testArgs ε p)) = scalarArgs [ε] := rfl

/-- The model errors, leaf penalties and pointwise charge length are exact
projections of the compared data. The check uses the mesh's own walls. -/
structure BoxReplayConditions (s : Layout P mesh) (maps : PenaltyMaps P mesh) (w : Tensor P)
    (errors : Fin n → ModelErrors) (charges : Fin n → ModeCharges) (leaves : Fin n → LeafValues) : Prop where
  passed : ∀ x, (certificate s maps).premise.Mem w x → (certificate s maps).conclusion.Mem w x
  error_eq : ∀ K, (s.errors K).eval (.cons w .nil) = .cons (errorVector (errors K)) .nil
  penalty_eq : ∀ K (ι : Resolved mesh K), (maps K ι).eval (.cons w .nil) =
    .cons (penaltyVector (leaves K) ι) .nil
  length_eq : ∀ K (ι : Resolved mesh K) p, p ∈ (CellMesh.decodeBox (s.wallsAt w) K).rect →
    (s.length K ι).eval (.cons w (scalarArgs [p.1,p.2])) = scalarArgs [(charges K).length ι p]

namespace BoxReplayConditions

variable {s : Layout P mesh} {maps : PenaltyMaps P mesh} {w : Tensor P}
  {errors : Fin n → ModelErrors} {charges : Fin n → ModeCharges} {leaves : Fin n → LeafValues}

private theorem checked (h : BoxReplayConditions s maps w errors charges leaves)
    (r : Region P Inputs) (hr : r ∈ checks s maps) (ε : ℝ) (hε : 0 < ε) (p : ℝ × ℝ) :
    r.Mem w (testArgs ε p) :=
  member_of_fold (checks s maps) _ w (testArgs ε p)
    (h.passed _ ((premise_mem w ε p).2 hε)) r hr

private theorem constants_mem (K : Fin n) : constantsCheck s K ∈ checks s maps := by
  apply List.mem_flatMap.mpr
  exact ⟨K,List.mem_finRange K,by simp⟩

private theorem row_mem (K : Fin n) (ι : Tested mesh K) : rowWeightCheck s K ι ∈ checks s maps := by
  apply List.mem_flatMap.mpr
  exact ⟨K,List.mem_finRange K,List.mem_append_left _ (List.mem_append_right _
    (List.mem_map_of_mem (mem_labelList _ ι)))⟩

private theorem mode_mem (K : Fin n) (ι : Resolved mesh K) : modeCheck s maps K ι ∈ checks s maps := by
  apply List.mem_flatMap.mpr
  exact ⟨K,List.mem_finRange K,List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨ι,mem_labelList _ ι,by simp⟩)⟩

private theorem point_mem (K : Fin n) (ι : Resolved mesh K) : pointCheck s maps K ι ∈ checks s maps := by
  apply List.mem_flatMap.mpr
  exact ⟨K,List.mem_finRange K,List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨ι,mem_labelList _ ι,by simp⟩)⟩

theorem constants_pos (h : BoxReplayConditions s maps w errors charges leaves) (K : Fin n) :
    let bc := s.decode w K
    0 < bc.sourceWeight ∧ 0 < bc.secondLength ∧ 0 ≤ bc.strainSlack ∧
      0 < bc.orthWeight ∧ ∀ ι, 0 ≤ bc.rowWeight ι := by
  intro bc
  have hs := signs_of_checks bc (fun ε hε => by
    have check := h.checked _ (constants_mem (s := s) (maps := maps) K) ε hε (0,0)
    simpa only [constantsCheck, Region.Mem, TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval,
      static_eval, slack_eval, Layout.constants_eval, signsArgs, Tuple.append] using check)
  refine ⟨hs.1,hs.2.1,hs.2.2.1,hs.2.2.2,?_⟩
  intro ι
  by_cases hi : ι ∈ (mesh.cells K).tested
  · apply rowSign_of_checks
    intro ε hε
    have check := h.checked _ (row_mem (s := s) (maps := maps) K ⟨ι,hi⟩) ε hε (0,0)
    have hr : (s.rowWeight K ⟨ι,hi⟩).eval (.cons w .nil) = scalarArgs [bc.rowWeight ι] := by
      simpa only [Layout.rowMap, dite_eq_left hi, bc] using s.rowMap_eval w K ι
    simpa only [rowWeightCheck, Region.Mem, TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval,
      static_eval, slack_eval, hr, scalarArgs, Tuple.append] using check
  · exact (s.rowWeight_zero w K ι hi).ge

theorem static_bounds (h : BoxReplayConditions s maps w errors charges leaves) (K : Fin n)
    (ι : Resolved mesh K) :
    let bc := s.decode w K
    let err := errors K
    let T := leaves K
    2*bc.sourceWeight*err.velocity^2 ≤ T.boxCurl ι ∧
      bc.strainSlack ≤ T.boxStrain ι ∧
      2*bc.sourceWeight*err.vorticity^2 + (if ι.val ∈ (mesh.cells K).tested then
        bc.rowWeight ι * (2*Real.pi*(labelTime ι : ℝ)*err.periodInverse)^2 else 0) ≤ T.boxVelocity ι ∧
      err.strain ≤ T.boxPairCurl ι ∧
      3/(2*Real.sqrt 2)*err.vorticityGrad*bc.secondLength ≤ T.boxPairStrain ι := by
  have hs := boxMargins_of_checks (s.decode w K) (errors K) (leaves K) ι
    (decide (ι.val ∈ (mesh.cells K).tested)) (labelTime ι)
    (fun ε hε => by
      have check := h.checked _ (mode_mem (s := s) (maps := maps) K ι) ε hε (0,0)
      simpa only [modeCheck, Region.Mem, TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval,
        static_eval, slack_eval, Layout.constants_eval, Layout.rowMap_eval, h.error_eq, h.penalty_eq,
        modeArgs, labelTime, scalarArgs, Tuple.append] using check)
  simpa only [decide_eq_true_eq] using hs

private theorem pointInputs_eval (h : BoxReplayConditions s maps w errors charges leaves) (K : Fin n)
    (ι : Resolved mesh K) (p : ℝ × ℝ) (hp : p ∈ (CellMesh.decodeBox (s.wallsAt w) K).rect) (ε : ℝ) :
    (pointInputs s maps K ι).eval (.cons w (testArgs ε p)) =
      pointArgs (errors K) (leaves K) ι ((charges K).length ι p) ε := by
  rw [pointInputs, TensorMap.pairMaps_eval, static_eval, h.error_eq]
  rw [TensorMap.pairMaps_eval, static_eval, h.penalty_eq]
  rw [TensorMap.pairMaps_eval, TensorMap.pipeMaps_eval, slack_eval]
  rw [clampPoint_eval s.walls K w ε p hp, h.length_eq K ι p hp]
  rfl

theorem point_velocity (h : BoxReplayConditions s maps w errors charges leaves) (K : Fin n)
    (ι : Resolved mesh K) (p : ℝ × ℝ) (hp : p ∈ (CellMesh.decodeBox (s.wallsAt w) K).rect) :
    3/(2*Real.sqrt 2)*(errors K).vorticityGrad/(charges K).length ι p ≤ (leaves K).boxPairVelocity ι := by
  apply pairVelocity_of_checks
  intro ε hε
  have check := h.checked _ (point_mem (s := s) (maps := maps) K ι) ε hε p
  change allPositive [[]]
    (((pointInputs s maps K ι).pipeMaps pairVelocityMargin).eval (.cons w (testArgs ε p))) at check
  rw [TensorMap.pipeMaps_eval, pointInputs_eval h K ι p hp ε] at check
  exact check

theorem sound (h : BoxReplayConditions s maps w errors charges leaves) (m : ℕ) (K : Fin n) :
    IsLeafBoxLink m (CellMesh.decodeBox (s.wallsAt w) K) (mesh.cells K).resolved (mesh.cells K).tested
      (errors K) (s.decode w K) (charges K) (leaves K) where
  constants_pos := h.constants_pos K
  box_curl ι hi := (h.static_bounds K ⟨ι,hi⟩).1
  box_strain ι hi := (h.static_bounds K ⟨ι,hi⟩).2.1
  box_velocity ι hi := (h.static_bounds K ⟨ι,hi⟩).2.2.1
  pair_curl ι hi := (h.static_bounds K ⟨ι,hi⟩).2.2.2.1
  pair_strain ι hi _ _ := (h.static_bounds K ⟨ι,hi⟩).2.2.2.2
  pair_velocity ι hi p hp := h.point_velocity K ⟨ι,hi⟩ p hp

theorem sound_on_mesh (h : BoxReplayConditions s maps w errors charges leaves) (m : ℕ)
    {M : Breakdown.CertCell.CellMesh} (hm : M = CellMesh.decodeMesh mesh (s.wallsAt w)) :
    let count : M.count = n := congrArg Breakdown.CertCell.CellMesh.count hm
    ∀ K, IsLeafBoxLink m (M.box K) (M.resolved K) (M.tested K)
      (errors (K.cast count)) (s.decode w (K.cast count)) (charges (K.cast count))
      (leaves (K.cast count)) := by
  subst M
  exact h.sound m

end BoxReplayConditions

end
end AlpogeBuckmaster.Translation.CellBoxReplay
