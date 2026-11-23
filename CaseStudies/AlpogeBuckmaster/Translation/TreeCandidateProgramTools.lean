import Auxiliary.CellMesh
import Certificate.TreeCandidateProgramTools
import Batteries.Tactic.OpenPrivate

namespace AlpogeBuckmaster.Translation.TreeCandidate.Program
open NumericalCertificates RealNode
open private member_of_fold from Auxiliary.CellMesh
open TensorMap (pipeMaps_eval pairMaps_eval)
noncomputable section

def read (map : Values P A) (w : Tensor P) : Tensor A :=
  (map.eval (.cons w .nil)).get .here

theorem readTuple (map : Values P A) (w : Tensor P) :
    map.eval (.cons w .nil) = .cons (read map w) .nil := by
  cases h : map.eval (.cons w .nil) with
  | cons a rest =>
    cases rest
    simp only [read,h,Tuple.get]

@[simp] theorem read_pipeMaps (a : Values P A) (b : Values A B) (w : Tensor P) :
    read (a.pipeMaps b) w = read b (read a w) := by
  unfold read
  rw [pipeMaps_eval]
  rw [readTuple a w]
  rfl

theorem read_pairKernel (a : Values P A) (b : Values P B) (m : TensorMap [A,B] [C])
    (w : Tensor P) :
    read ((a.pairMaps b).pipeMaps m) w =
      (m.eval (.cons (read a w) (.cons (read b w) .nil))).get .here := by
  unfold read
  rw [pipeMaps_eval, pairMaps_eval, readTuple a w, readTuple b w]
  rfl

theorem collect_cons_eval (m : Values P A) (ms : Tuple (Values P) ts) (w : Tensor P) :
    (collect (.cons m ms)).eval (.cons w .nil) =
      .cons (read m w) ((collect ms).eval (.cons w .nil)) := by
  rw [collect, pairMaps_eval, readTuple]
  rfl

@[simp] theorem collect_nil_eval (w : Tensor P) :
    (collect (P := P) .nil).eval (.cons w .nil) = .nil := rfl

@[simp] theorem static_eval (m : TensorMap [P] ts) (w : Tensor P) (q : Tuple Tensor (Tests width)) :
    (static m).eval (.cons w q) = m.eval (.cons w .nil) := by
  rw [static,pipeMaps_eval]
  rfl

def tests (x : Fin width → ℝ) (ε : ℝ) : Tuple Tensor (Tests width) :=
  .cons (fun o => x (o 0)) (.cons (fun _ => ε) .nil)

theorem vector_eval (w : Tensor P) (x : Fin width → ℝ) (ε : ℝ) :
    vector.eval (.cons w (tests x ε)) = .cons (fun o => x (o 0)) .nil := rfl

theorem slack_eval (w : Tensor P) (x : Fin width → ℝ) (ε : ℝ) :
    slack.eval (.cons w (tests x ε)) = .cons (fun _ => ε) .nil := rfl

theorem kernel_mem {ss : List Shape} (args : TensorMap (P :: Tests width) ts)
    (kernel : TensorMap ts (ss.map fun s => (⟨.real,s⟩ : TensorTy)))
    (w : Tensor P) (q : Tuple Tensor (Tests width)) :
    (fromKernel args kernel).Mem w q ↔ allPositive ss (kernel.eval (args.eval (.cons w q))) := by
  rw [fromKernel,Region.Mem,pipeMaps_eval]

theorem witness_mem (checks : List (Region P (Tests width))) (w : (certificate checks).witness)
    (r : Region P (Tests width)) (mem : r ∈ checks) (x : Fin width → ℝ) (ε : ℝ) (he : 0 < ε) :
    r.Mem w.val (tests x ε) := by
  have premise : (certificate checks).premise.Mem w.val (tests x ε) := ⟨fun _ => he,trivial⟩
  exact member_of_fold _ _ _ _ (w.property _ premise) _ mem

end
end AlpogeBuckmaster.Translation.TreeCandidate.Program
