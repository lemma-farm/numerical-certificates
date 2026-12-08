import bridge.Mesh
import NumericalCertificates.Auxiliary.Shared

/-! Project a cell's vertex table from the witness shared by its queries. -/

namespace NonUniqueEuler.Verify.Contract.Path

open NumericalCertificates.Auxiliary

open NumericalCertificates

def vertices {l : Contract.Layout} (run : RunLayout l) (c : Fin run.size)
    (w : Tensor (Master l)) : Tensor (Data (run.segments c)) :=
  fun ij => readInt w (Field.vertex (run.vertex c (ij 0))) (ij 1)

noncomputable def witnessMap {l : Contract.Layout} (run : RunLayout l) (c : Fin run.size) :
    TensorMap [Master l] [Data (run.segments c)] :=
  .bind (gather (s := (Data (run.segments c)).shape) .here
      (fun ij => masterIndex (Field.vertex (run.vertex c (ij 0))) (ij 1)))
    (.ret (.cons .here .nil))

noncomputable def obligation {l : Contract.Layout} (run : RunLayout l) (c : Fin run.size) :
    Obligation (Master l) where
  parameter := Data (run.segments c)
  inputs := []
  claim := certificate (run.path c)
  witnessMap := witnessMap run c

theorem witnessMap_eval {l : Contract.Layout} (run : RunLayout l) (c : Fin run.size)
    (w : Tensor (Master l)) :
    (witnessMap run c).eval (.cons w .nil) = .cons (vertices run c w) .nil := by
  change Tuple.cons ((gather (s := (Data (run.segments c)).shape) .here (fun ij =>
    masterIndex (Field.vertex (run.vertex c (ij 0))) (ij 1))).eval (.cons w .nil)) .nil = _
  apply congrArg (fun t : Tensor (Data (run.segments c)) => Tuple.cons t .nil)
  funext ij
  rw [gather_eval]
  rfl

theorem obligation_holds_iff {l : Contract.Layout} (run : RunLayout l) (c : Fin run.size)
    (w : Tensor (Master l)) :
    (obligation run c).HoldsAt w ↔
      (certificate (run.path c)).conclusion.Mem (vertices run c w) .nil := by
  have hw : (obligation run c).witness w = vertices run c w := by
    unfold Obligation.witness
    change ((witnessMap run c).eval (.cons w .nil)).get .here = _
    rw [witnessMap_eval]
    rfl
  unfold Obligation.HoldsAt
  rw [hw]
  refine ⟨fun h => h .nil trivial, ?_⟩
  rintro h ⟨⟩ _
  exact h

end NonUniqueEuler.Verify.Contract.Path
