import Batteries.Tactic.OpenPrivate
import Auxiliary.ProfilePhase

namespace AlpogeBuckmaster.Translation.ProfileField
open NumericalCertificates RealNode
open private FieldSpec.payload from Certificate.ProfileField
noncomputable section

/-- The offset of a tangent payload follows the centre and every preceding tangent. -/
def tangentOffset (c : Chart) (f : FieldSpec) (fs : List FieldSpec) (i : ℕ) : ℕ :=
  header c + FieldSpec.payload f + ((fs.take i).map FieldSpec.payload).sum

/-- Extract one tangent together with the shared step, base phase and rates. -/
def tangentData (c : Chart) (f : FieldSpec) (fs : List FieldSpec) (w : Tensor (FamilyData c f fs))
    (i : Fin fs.length) : Tensor (Data ((fs.get i).chart c) (fs.get i).members) :=
  (extract c (fs.get i) (tangentOffset c f fs i.val) (.here : Slot [FamilyData c f fs] _)).eval
    (.cons w .nil)

attribute [local irreducible] Region.Mem

set_option maxHeartbeats 600000 in
private theorem checks_at (c : Chart) (fs : List FieldSpec) (offset : ℕ) (w : Tensor (Vec n))
    (ε : Tensor R0) (ok : (familyChecks c n offset fs).Mem w (.cons ε .nil)) (i : Fin fs.length) :
    let g := fs.get i
    (certificate (g.chart c) g.members).conclusion.Mem
      ((extract c g (offset + ((fs.take i.val).map FieldSpec.payload).sum)
        (.here : Slot [Vec n] _)).eval (.cons w .nil)) (.cons ε .nil) := by
  induction fs generalizing offset with
  | nil => exact Fin.elim0 i
  | cons g gs ih =>
    simp only [familyChecks, Region.inter_mem] at ok
    refine Fin.cases ?_ (fun j => ?_) i
    · have first := ok.1
      unfold Region.Mem at first ⊢
      change allPositive _ ((TensorMap.pipeMaps _ _).eval _) at first
      rw [TensorMap.pipeMaps_eval] at first
      simp only [Fin.val_zero, List.take_zero, List.map_nil, List.sum_nil, Nat.add_zero, List.get_cons_zero]
      exact first
    · simpa only [Fin.val_succ, List.take_succ_cons, List.map_cons, List.sum_cons, Nat.add_assoc,
        List.get_cons_succ'] using ih (offset + FieldSpec.payload g) ok.2 j

set_option maxHeartbeats 600000 in
/-- The tangent tensor read by the evaluator is itself a valid field witness. -/
def tangentWitness (c : Chart) (f : FieldSpec) (fs : List FieldSpec) (arity : fs.length = c.parameters)
    (w : (affineCertificate c f fs arity).witness) (i : Fin fs.length) :
    (certificate ((fs.get i).chart c) (fs.get i).members).witness := by
  refine ⟨tangentData c f fs w.val i, ?_⟩
  intro xs
  cases xs with | cons ε xs =>
  cases xs
  intro hp
  have pre : (affineCertificate c f fs arity).premise.Mem w.val (.cons ε .nil) := by
    unfold Region.Mem at hp ⊢
    exact hp
  have ok := w.property _ pre
  simp only [affineCertificate, familyChecks, Region.inter_mem] at ok
  exact checks_at c fs _ w.val ε ok.2 i

end
end AlpogeBuckmaster.Translation.ProfileField
