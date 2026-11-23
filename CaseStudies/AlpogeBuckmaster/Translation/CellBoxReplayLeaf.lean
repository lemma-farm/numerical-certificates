import Translation.CellBoxReplay
import Translation.CellLeafData

namespace AlpogeBuckmaster.Translation.CellBoxReplay

open NumericalCertificates RealNode Breakdown.CertCell CellCalculus
open ModeCover (scalarArgs)

noncomputable section

variable {n : ℕ}

def leafMaps (leaf : CellLeaf.Layout P n) : PenaltyMaps P leaf.mesh :=
  fun K ι => (leaf.field K ι).penalties

theorem leafMaps_eval (leaf : CellLeaf.Layout P n) (w : Tensor P) (K : Fin n)
    (ι : Resolved leaf.mesh K) :
    (leafMaps leaf K ι).eval (.cons w .nil) = .cons (penaltyVector (CellLeaf.decode leaf w K) ι) .nil := by
  let t := (leafMaps leaf K ι).eval (.cons w .nil)
  have ht : t = .cons (t.get .here) .nil := by cases t with | cons v tail => cases tail; rfl
  change t = _
  rw [ht]
  congr 1
  have read := CellLeaf.penaltyVector_of_mem leaf w K ι.val ι.property
  change CellLeaf.penaltyVector leaf w K ι.val = t.get .here at read
  rw [← read]
  funext o
  have ho : vecCoord (o 0) = o := by
    funext j
    exact Fin.cases rfl (fun i => Fin.elim0 i) j
  have atIndex (i : Fin 6) : CellLeaf.penaltyVector leaf w K ι (vecCoord i) =
      penaltyVector (CellLeaf.decode leaf w K) ι (vecCoord i) := by
    fin_cases i <;> rfl
  rw [← ho]
  exact atIndex (o 0)

theorem modelErrors_project (model : InstanceModel.Layout n)
    (view : TensorMap [P] [InstanceModel.Data model]) (w : Tensor P) (K : Fin n) :
    (view.pipeMaps (errorValues model K)).eval (.cons w .nil) =
      .cons (errorVector (InstanceModel.errors model ((view.eval (.cons w .nil)).get .here) K)) .nil := by
  rw [TensorMap.pipeMaps_eval]
  generalize view.eval (.cons w .nil) = t
  cases t with
  | cons v tail =>
    cases tail
    exact errorValues_eval model v K

/-- The same checked leaf table supplies the six penalties in the actual
cell-calculus entry. -/
theorem box_link_of_leaf_witness (leaf : CellLeaf.Layout P n) (s : Layout P leaf.mesh)
    (w : (certificate s (leafMaps leaf)).witness) (D : CellLayerData k C nE nM)
    (hm : D.mesh = CellMesh.decodeMesh leaf.mesh (s.wallsAt w.val))
    (R : CellCalculusEntry D)
    (error_eq : let count : D.mesh.count = n := congrArg Breakdown.CertCell.CellMesh.count hm
      ∀ K : Fin n, (s.errors K).eval (.cons w.val .nil) =
        .cons (errorVector (D.modelErrors (K.cast count.symm))) .nil)
    (length_eq : let count : D.mesh.count = n := congrArg Breakdown.CertCell.CellMesh.count hm
      ∀ (K : Fin n) (ι : Resolved leaf.mesh K) p, p ∈ (CellMesh.decodeBox (s.wallsAt w.val) K).rect →
        (s.length K ι).eval (.cons w.val (scalarArgs [p.1,p.2])) =
          scalarArgs [(D.charges (some (K.cast count.symm))).length ι p]) :
    let count : D.mesh.count = n := congrArg Breakdown.CertCell.CellMesh.count hm
    let R' := CellLeaf.withLeaves leaf w.val count (s.withBoxConstants w.val count R)
    ∀ K, IsLeafBoxLink D.azimuthOrder (D.mesh.box K) (D.mesh.resolved K) (D.mesh.tested K)
      (D.modelErrors K) (R'.boxConstants K) (D.charges (some K)) (R'.leaves K) := by
  intro count R' K
  let errors (I : Fin n) := D.modelErrors (I.cast count.symm)
  let charges (I : Fin n) := D.charges (some (I.cast count.symm))
  let links : BoxReplayConditions s (leafMaps leaf) w.val errors charges (CellLeaf.decode leaf w.val) :=
    ⟨w.property, error_eq, leafMaps_eval leaf w.val, length_eq⟩
  have result := links.sound_on_mesh D.azimuthOrder hm K
  change IsLeafBoxLink D.azimuthOrder (D.mesh.box K) (D.mesh.resolved K) (D.mesh.tested K)
    (D.modelErrors ((K.cast count).cast count.symm)) (R'.boxConstants K)
    (D.charges (some ((K.cast count).cast count.symm))) (R'.leaves K) at result
  have cast_cancel : (K.cast count).cast count.symm = K := Fin.ext rfl
  rw [cast_cancel] at result
  exact result

end
end AlpogeBuckmaster.Translation.CellBoxReplay
