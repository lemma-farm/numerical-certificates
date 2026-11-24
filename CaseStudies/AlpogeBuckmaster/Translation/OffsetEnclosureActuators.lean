import Translation.OffsetEnclosureProgramInputs
import Auxiliary.ReductionActuatorPairingField
import Translation.PlaneJoins

namespace AlpogeBuckmaster.Translation.OffsetEnclosure
open NumericalCertificates RealNode Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape
open InstantiationCandidate (Layout)
open PotentialEntry (read read_pipe)
open ShiftEnclosure (vectorTensor)
open private actuatorRows from Certificate.OffsetEnclosurePrograms
open private dataMap from Certificate.AppendBlock
open private dataMap_eval from Auxiliary.OffsetEnclosureCandidate
open private one from Translation.AppendBlock
open private actuator_evaluate from Auxiliary.ReductionActuatorPairingField
noncomputable section

/-- The common actuator table is the row prefix of the same reduction data. -/
def actuatorTable (s : Layout n) (p : Tensor (ReductionCandidate.Data s)) :
    Tensor (RowActuators.Data s.base.base) :=
  read ((shapePrefix s).pipeMaps (ShapeCandidate.baseInput s.base.base)) p

private abbrev actuatorLayout (s : Layout n) := RowActuators.supportLayout s.base.base
private abbrev actuatorMembers (s : Layout n) (i : Fin (count s)) :=
  ((actuatorLayout s).members i).map ProfileField.CompactMember.rep

private def actuatorField (s : Layout n) (p : Tensor (ReductionCandidate.Data s)) (i : Fin (count s)) :
    Tensor (ProfileField.Data ((actuatorLayout s).chart i) (actuatorMembers s i)) :=
  read ((actuatorLayout s).field i) (actuatorTable s p)

/-- The exact physical actuator decoded from one row's compact profile. -/
def actuatorModel (s : Layout n) (p : Tensor (ReductionCandidate.Data s)) (i : Fin (count s)) :
    ℝ → Space → Space :=
  let c := (actuatorLayout s).chart i
  let rs := actuatorMembers s i
  let a := actuatorField s p i
  shapeInfoField (ProfileField.shapeParams c rs a) (ProfileField.givenJets c rs a).model

theorem actuatorModel_eq (s : Layout n) (p : Tensor (ReductionCandidate.Data s))
    (D : CellLayerData (count s) C nE nM) (F : GivenShapeEntry (count s)) :
    actuatorModel s p = (ActuatorSupport.withActuators (RowActuators.supportLayout s.base.base)
      (actuatorTable s p) D F).cert.actuator := rfl

private def supportWitness (s : Layout n) (m : ℕ) (w : (candidate s m).witness) :
    (ActuatorSupport.certificate (actuatorLayout s)).witness :=
  let b := OffsetEnclosure.baseWitness s m w
  let ref := AppendBlock.baseWitness (ReferenceInstantiation.certificate s) (AdjointLinks.coefficientBlock (count s)) b
  let inst := ReferenceInstantiation.baseWitness s ref
  let adj := InstantiationCandidate.baseWitness s inst
  let con := AdjointCandidate.constantsWitness s.base adj
  let shape := CellConstants.shapeWitness s.base.base con
  let row := ShapeCandidate.baseWitness s.base.base shape
  RowActuators.actuatorWitness s.base.base row

set_option maxRecDepth 3500 in
private theorem supportWitness_table (s : Layout n) (m : ℕ) (w : (candidate s m).witness) :
    (supportWitness s m w).val = actuatorTable s (baseData s m w.val) := by
  rw [actuatorTable,read_pipe,shapePrefix_read]
  rfl

abbrev ActuatorAgreement := ∀ (c : ProfileField.Chart) (rs : List ProfileField.Member)
    (a : (ProfileField.certificate c rs).witness), ProfileField.AgreesWithPaper c rs a.val

set_option maxHeartbeats 600000 in
private theorem actuator_eval (s : Layout n) (m : ℕ) (w : (candidate s m).witness)
    (agree : ActuatorAgreement) (i : Fin (count s)) (q : Fin (count s) → ℝ) (t : ℝ) (y : Space) :
    let p := baseData s m w.val
    (actuator s i).eval (fieldInput s p q t y) = .cons (vectorTensor (actuatorModel s p i t y)) .nil := by
  intro p
  let r := actuatorLayout s
  let c := r.chart i
  let rs := actuatorMembers s i
  let a := actuatorField s p i
  let rows := (shapePrefix s).pipeMaps (ShapeCandidate.baseInput s.base.base)
  let data := rows.pipeMaps (r.field i)
  have hread : data.eval (.cons p .nil) = .cons a .nil := by
    rw [one (data.eval (.cons p .nil))]
    congr 1
  have reduce : (dataMap data (Query s)).eval (fieldInput s p q t y) = .cons a .nil :=
    (dataMap_eval data p _).trans hread
  unfold actuator
  erw [TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval, reduce]
  change (ProfileField.evaluate c rs).eval (.cons a (.cons (fun _ => ((0 : ℤ) : ℝ))
    (.cons (scalar t) (.cons (vectorTensor y) .nil)))) = _
  simp only [Int.cast_zero]
  let aw := ActuatorSupport.fieldWitness r (supportWitness s m w) i
  let field := ProfileField.compactField_base c (r.members i) (r.edge i) aw
  have field_eq : field.val = a := by
    change read (r.field i) (supportWitness s m w).val = a
    rw [supportWitness_table s m w]
    rfl
  have ha : ProfileField.AgreesWithPaper c rs a := field_eq ▸ agree c rs field
  exact actuator_evaluate c rs a ha t y

private theorem matrixEta (o : Coord [k,3]) : pairCoord (o 0) (o 1) = o := by
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  exact Fin.cases rfl (fun j' => Fin.elim0 j') j

set_option maxHeartbeats 600000 in
private theorem actuatorRows_eval (s : Layout n) (env : Tuple Tensor (FieldInputs s))
    (b : Fin (count s) → Space) (h : ∀ i, (actuator s i).eval env = .cons (vectorTensor (b i)) .nil)
    (ids : List (Fin (count s))) :
    (actuatorRows s ids).eval env = .cons (fun o : Coord [count s,3] =>
      (ids.map fun j => if o 0 = j then b j (o 1) else 0).sum) .nil := by
  induction ids with
  | nil =>
    change (Tuple.cons (F:=Tensor) (a:=Mat (count s) 3) (fun _ => ((0 : ℤ) : ℝ)) .nil) = _
    simp only [Int.cast_zero]
    rfl
  | cons j rest ih =>
    unfold actuatorRows
    rw [TensorMap.pipeMaps_eval,TensorMap.pairMaps_eval,h j,ih]
    let old (o : Coord [count s,3]) : ℝ := (rest.map fun i => if o 0 = i then b i (o 1) else 0).sum
    let gate (i j : ℕ) := PlaneJoins.gate (k := .real) i j
    let row (o : Coord [count s,3]) : ℝ := ∑ x : Coord [3], ∑ z : Coord [count s,3],
      (gate (o 0).val j.val * b j (x 0) + old z) * gate (o 1).val (x 0).val *
        gate (o 0).val (z 0).val * gate (o 1).val (z 1).val
    change (Tuple.cons (F:=Tensor) (a:=Mat (count s) 3) row .nil) = _
    apply congrArg (fun z : Tensor (Mat (count s) 3) => Tuple.cons z .nil)
    funext o
    let l : Fin (count s) := o 0
    let r : Fin 3 := o 1
    have eta : pairCoord l r = o := matrixEta o
    unfold row
    rw [sumVector]
    simp only [sumMatrix]
    change (∑ x : Fin 3, ∑ a : Fin (count s), ∑ i : Fin 3,
      (gate l.val j.val * b j x + old (pairCoord a i)) * gate r.val x.val *
        gate l.val a.val * gate r.val i.val) = (if l = j then b j r else 0) + old o
    simp only [gate,PlaneJoins.gate_real_fin,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,
      Finset.mem_univ,ite_true,eta,ite_mul,one_mul,zero_mul]

/-- The moving and fixed-phase defect programs use the same actuator vector
as the decoded paper certificate, in its original row order. -/
theorem actuators_eval (s : Layout n) (m : ℕ) (w : (candidate s m).witness) (agree : ActuatorAgreement)
    (q : Fin (count s) → ℝ) (t : ℝ) (y : Space) :
    let p := baseData s m w.val
    (actuators s).eval (fieldInput s p q t y) =
      .cons (fun o : Coord [count s,3] => actuatorModel s p (o 0) t y (o 1)) .nil := by
  intro p
  unfold actuators
  rw [actuatorRows_eval s _ (fun i => actuatorModel s p i t y) (fun i => actuator_eval s m w agree i q t y)]
  apply congrArg (fun z : Tensor (Mat (count s) 3) => Tuple.cons z .nil)
  funext o
  let l : Fin (count s) := o 0
  let r : Fin 3 := o 1
  erw [← List.ofFn_id,List.map_ofFn,List.sum_ofFn]
  change (∑ j : Fin (count s), if l = j then actuatorModel s p j t y r else 0) = actuatorModel s p l t y r
  simp

end
end AlpogeBuckmaster.Translation.OffsetEnclosure
