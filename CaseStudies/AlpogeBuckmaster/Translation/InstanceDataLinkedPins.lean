import Certificate.InstanceDataLinkedPins
import Translation.InstanceDataPins
import Translation.LinkedPotentials

namespace AlpogeBuckmaster.Translation.InstanceData.LinkedPins
open NumericalCertificates Breakdown.CertCell Breakdown.CellLayerSystem
open LinkedPotentials (Layout Data Tests parameters)
open private positive_premise mesh_eq partial_geometry carried_pins pinField_eq from Translation.LinkedPotentials
open private pull_mem from Translation.AppendBlock
noncomputable section

attribute [local irreducible] Region.Mem

def baseWitness (s : Layout n) (w : (certificate s).witness) : (LinkedPotentials.certificate s).witness :=
  ⟨w.val,fun xs h => by
    have pass := w.property xs h
    simp only [certificate,Region.inter_mem] at pass
    exact pass.1⟩

set_option maxHeartbeats 500000 in
def pinWitness (s : Layout n) (w : (certificate s).witness) :
    (InstanceDataPins.certificate (pinLayout s)).witness := by
  refine ⟨w.val,?_⟩
  intro xs hp
  cases xs with | cons ε tail =>
    cases tail
    have he : ∀ o, 0 < ε o := by unfold Region.Mem at hp; exact hp.1
    let z : Tuple Tensor (Tests s).tail := .cons (fun _ => 0) (.cons (fun _ => 0)
      (.cons (fun _ => 0) (.cons (fun _ => 0) (.cons (fun _ => 0)
        (.cons (fun _ => 0) (.cons (fun _ => 0) .nil))))))
    have pre : (certificate s).premise.Mem w.val (.cons ε z) := positive_premise s w.val ε z he
    have pass := w.property (.cons ε z) pre
    simp only [certificate,Region.inter_mem] at pass
    exact (pull_mem (LinkedPotentials.potentialArgs s) _ _ _ _ _
      (show (LinkedPotentials.potentialArgs s).eval (.cons w.val (.cons ε z)) = .cons w.val (.cons ε .nil)
        from rfl)).mp pass.2

private theorem transport_closed (M N : CellMesh) (F : Fin k → CellMatField M.count)
    (G : Fin k → CellMatField N.count) (mesh : M = N) (p : HEq F G)
    (h : ∀ i, (G i).IsConjugateClosed N.box) :
    ∀ i, (F i).IsConjugateClosed M.box := by
  subst N
  exact eq_of_heq p ▸ h

set_option maxHeartbeats 700000 in
theorem isPinInstance_of_pins (s : Layout n) (w : (InstanceDataPins.certificate (pinLayout s)).witness) (reps : Finset (ℤ × ℤ))
    (D : CellLayerData (parameters s) C nE nM) (count : D.mesh.count = n)
    (B : ReductionEntries (parameters s))
    (mesh : IsCellMesh (LinkedPotentials.decodedData s w.val reps D count B).mesh)
    (azimuth : (LinkedPotentials.decodedData s w.val reps D count B).azimuthOrder = 19) :
    Instance.IsPinInstance (LinkedPotentials.decodedData s w.val reps D count B) := by
  let d := LinkedPotentials.decodedData s w.val reps D count B
  let p := (LinkedPotentials.potentials s w.val).pins
  have mm : d.mesh = p.mesh := mesh_eq s w.val reps D count B
  have pp : HEq d.pinValues p.pinCells :=
    ((partial_geometry s.base (LinkedPotentials.baseData s w.val) reps
      (LinkedPotentials.pinAmbient s w.val D count) count B).2.2.1).trans
      (heq_of_eq (carried_pins count p.pinCells))
  have closure (i : Fin (parameters s)) : (p.pinCells i).IsConjugateClosed p.mesh.box :=
    InstanceDataPins.conjugateClosed_of_witness (pinLayout s) w p.mesh.box i
  exact ⟨mesh, (LinkedPotentials.pin_eq s w.val reps D count B).trans (pinField_eq s w.val reps D count B azimuth),
    transport_closed d.mesh p.mesh d.pinValues p.pinCells mm pp closure⟩

theorem isPinInstance (s : Layout n) (w : (certificate s).witness) (reps : Finset (ℤ × ℤ))
    (D : CellLayerData (parameters s) C nE nM) (count : D.mesh.count = n)
    (B : ReductionEntries (parameters s))
    (mesh : IsCellMesh (LinkedPotentials.decodedData s w.val reps D count B).mesh)
    (azimuth : (LinkedPotentials.decodedData s w.val reps D count B).azimuthOrder = 19) :
    Instance.IsPinInstance (LinkedPotentials.decodedData s w.val reps D count B) :=
  isPinInstance_of_pins s (pinWitness s w) reps D count B mesh azimuth

end
end AlpogeBuckmaster.Translation.InstanceData.LinkedPins
