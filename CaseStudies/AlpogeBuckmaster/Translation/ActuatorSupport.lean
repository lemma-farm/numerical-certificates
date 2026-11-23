import Certificate.ActuatorSupport
import Translation.CellCover
import Translation.FieldRadius

namespace AlpogeBuckmaster.Translation.ActuatorSupport
open NumericalCertificates ProfileField Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape
open private witnessArg slack point from Certificate.ActuatorSupport
noncomputable section

private abbrev read (f : TensorMap [P] [Q]) (w : Tensor P) := (f.eval (.cons w .nil)).get .here

def supportRadius (s : Layout P n k) (w : Tensor P) : ℝ :=
  read s.radius w (fun j => Fin.elim0 j)

private theorem one (v : Tuple Tensor [t]) : v = .cons (v.get .here) .nil := by
  cases v with | cons a tail => cases tail; rfl

private theorem read_radius (s : Layout P n k) (w : Tensor P) :
    s.radius.eval (.cons w .nil) = .cons (fun _ => supportRadius s w) .nil := by
  rw [one (s.radius.eval _)]
  congr 1
  funext u
  exact congrArg (read s.radius w) (funext fun j => Fin.elim0 j)

private theorem fold_mem (s : Layout P n k) (w : Tensor P) (xs : Tuple Tensor Tests)
    (ids : List (Fin k)) (h : (ids.foldr (fun i rest => (fieldCheck s i).inter rest) (coverCheck s)).Mem w xs) :
    (coverCheck s).Mem w xs ∧ ∀ i ∈ ids, (fieldCheck s i).Mem w xs := by
  induction ids with
  | nil => exact ⟨h, by simp⟩
  | cons i is ih =>
    obtain ⟨head, tail⟩ := (Region.inter_mem _ _ _ _).mp h
    obtain ⟨cover,fields⟩ := ih tail
    exact ⟨cover,fun j hj => (List.mem_cons.mp hj).elim (fun eq => eq ▸ head) (fields j)⟩

private theorem all_checks (s : Layout P n k) (w : (certificate s).witness)
    (ε r z : Tensor R0) (he : ∀ u, 0 < ε u) :
    let xs := Tuple.cons (F := Tensor) (a := R0) ε (.cons (a := R0) r (.cons (a := R0) z .nil))
    (coverCheck s).Mem w.val xs ∧ ∀ i, (fieldCheck s i).Mem w.val xs := by
  intro xs
  have h := w.property xs (by exact ⟨he,trivial⟩)
  obtain ⟨hc,hf⟩ := fold_mem s w.val xs _ h
  exact ⟨hc,fun i => hf i (List.mem_finRange i)⟩

private theorem pull_mem (args : TensorMap (P :: Tests) (Q :: T)) (region : Region Q T)
    (w : Tensor P) (xs : Tuple Tensor Tests) (v : Tensor Q) (ys : Tuple Tensor T)
    (eq : args.eval (.cons w xs) = .cons v ys) (h : (pull args region).Mem w xs) :
    region.Mem v ys := by
  unfold pull Region.Mem at h
  rw [TensorMap.pipeMaps_eval,eq] at h
  exact h

private theorem field_facts (s : Layout P n k) (w : (certificate s).witness) (i : Fin k)
    (ε : Tensor R0) (he : ∀ u, 0 < ε u) :
    let v := read (s.field i) w.val
    let e := s.edge i
    (compactField (s.chart i) (s.members i) e).conclusion.Mem v (.cons ε .nil) ∧
    (radiusCheck (s.chart i) (s.members i) e).Mem v (.cons ε (.cons (fun _ => supportRadius s w.val) .nil)) := by
  intro v e
  have both := (Region.inter_mem _ _ _ _).mp ((all_checks s w ε (fun _ => 0) (fun _ => 0) he).2 i)
  constructor
  · refine pull_mem _ _ _ _ _ _ ?_ both.1
    rw [TensorMap.pairMaps_eval,TensorMap.pipeMaps_eval]
    exact congrArg (fun fields => Tuple.append fields (.cons (a := R0) ε .nil))
      (one ((s.field i).eval (.cons w.val .nil)))
  · refine pull_mem _ _ _ _ _ _ ?_ both.2
    simp only [radiusArgs,TensorMap.pairMaps_eval,TensorMap.pipeMaps_eval]
    change ((s.field i).eval (.cons w.val .nil)).append
      ((Tuple.cons (a := R0) ε .nil).append (s.radius.eval (.cons w.val .nil))) = _
    rw [one ((s.field i).eval _),read_radius]
    rfl

def fieldWitness (s : Layout P n k) (w : (certificate s).witness) (i : Fin k) :
    (compactField (s.chart i) (s.members i) (s.edge i)).witness :=
  ⟨read (s.field i) w.val,by
    intro xs h
    cases xs with | cons ε xs =>
      cases xs
      exact (field_facts s w i ε h.1).1⟩

def shapeEntryFromReference (s : Layout P n k) (w : Tensor P) (params : ShapeParams)
    (model : TimeFieldData) : GivenShapeEntry k where
  params := params
  model := model
  actuatorParams i := shapeParams (s.chart i) ((s.members i).map CompactMember.rep) (read (s.field i) w)
  actuators i := (givenJets (s.chart i) ((s.members i).map CompactMember.rep) (read (s.field i) w)).model
  actuatorEdge i := read (s.field i) w (vecCoord (s.edge i))

/-- Install all compact actuators and their edges from the parent candidate. -/
def shapeEntry (s : Layout P n k) (w : Tensor P) (base : GivenShapeEntry k) : GivenShapeEntry k :=
  shapeEntryFromReference s w base.params base.model

def withActuators (s : Layout P n k) (w : Tensor P) (D : CellLayerData k C nE nM) (F : GivenShapeEntry k) :
    CellLayerData k C nE nM :=
  let f := shapeEntry s w F
  {D with cert := {D.cert with actuator := fun i => shapeInfoField (f.actuatorParams i) (f.actuators i)}}

/-- Recover every actuator support condition, including the square cover of the
decoded mesh. Regularity of orbit closure is the authors' uniform jet theorem. -/
theorem actuatorSupportFacts
    (regularity : ∀ J : GivenJetData, IsGivenJetData J → IsTimeFieldData J.model)
    (s : Layout P n k) (w : (certificate s).witness)
    (D : CellLayerData k C nE nM) (F : GivenShapeEntry k)
    (mesh : D.mesh = CellMesh.decodeMesh s.mesh (read s.walls w.val)) :
    ActuatorSupportFacts (withActuators s w.val D F) (shapeEntry s w.val F) (supportRadius s w.val) := by
  constructor
  · intro i; rfl
  · intro i
    exact shapeParams_valid _ _ (compactField_base _ _ _ (fieldWitness s w i))
  · intro i
    exact compactField_of_jet_regularity regularity _ _ _ (fieldWitness s w i)
  · intro i
    exact (compactField_support _ _ _ (fieldWitness s w i)).2.2.1
  · intro i
    exact radius_le _ _ _ (fieldWitness s w i) _ (fun ε he => (field_facts s w i ε he).2)
  · change ∀ p : ℝ × ℝ, p ∈ Set.Icc 0 _ ×ˢ Set.Icc 0 _ → ∃ i, p ∈ (D.mesh.box i).rect
    rw [mesh]
    apply CellCover.covers s.mesh (read s.walls w.val) (supportRadius s w.val)
    intro ε he r z
    refine pull_mem _ _ _ _ _ _ ?_ ((all_checks s w (fun _ => ε) (fun _ => r) (fun _ => z) (fun _ => he)).1)
    simp only [radiusArgs, TensorMap.pairMaps_eval, TensorMap.pipeMaps_eval]
    change (s.walls.eval (.cons w.val .nil)).append
      (((Tuple.cons (a := R0) (fun _ => ε) .nil).append (s.radius.eval (.cons w.val .nil))).append
        (.cons (a := R0) (fun _ => r) (.cons (a := R0) (fun _ => z) .nil))) = _
    rw [one (s.walls.eval _),read_radius]
    rfl

end
end AlpogeBuckmaster.Translation.ActuatorSupport
