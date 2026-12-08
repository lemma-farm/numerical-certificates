import Translation.TreeGaugeEndpointCodes
import Translation.TreeCandidateGaugeProgram

namespace AlpogeBuckmaster.Translation.TreeGaugePhysical
open NumericalCertificates RealNode Breakdown.CertCell
open Breakdown.CellCert.CellCoordinates TreeCandidate TreeCandidate.Program
open ComplexNode (CVec CMat)
open TreeGauge (PressureFace pressureZero pressureDirection_eq pressureDirections pressureEnds)
open private pressureEnds_eq from Translation.TreeGaugeChecks
open private reads from Translation.TreeCandidateGaugeProgram
noncomputable section

variable {P : TensorTy}

/-- A family of gauge queries with static pressure flags and native key IDs.
The numeric pressure inputs are evaluated on the shared parent. -/
structure Queries (P : TensorTy) (rows terms keys : ℕ) where
  input : PressureInputs P rows terms
  address : Fin rows → Address keys
  active : Fin rows → Bool
  radial : Fin rows → Bool

structure Queries.Matches (q : Queries P rows terms keys) (w : Tensor P)
    (dictionary : Fin keys → SkeletonKey) : Prop where
  faces : q.input.Matches w (fun r => PressureFace.ofKey (addressKey dictionary (q.address r)))
  active : ∀ r, q.active r = pressureZero (addressKey dictionary (q.address r))
  radial : ∀ r, q.radial r = (PressureFace.ofKey (addressKey dictionary (q.address r))).radial

def Queries.direction (q : Queries P rows terms keys) (tree : Values P (CVec total))
    (a : TreeGauge.Codes classes keys) (ends : Fin count → GaugeEndpoint classes keys) :
    Values P (Mat rows classes) :=
  nativeDirection q.input tree a ends q.address q.active q.radial

theorem Queries.direction_at (q : Queries P rows terms keys) (tree : Values P (CVec total))
    (w : Tensor P) (a : TreeGauge.Codes classes keys) (ends : Fin count → GaugeEndpoint classes keys)
    (dictionary : Fin keys → SkeletonKey) (unique : Function.Injective dictionary)
    (h : q.Matches w dictionary) (i : Fin rows) (j : Fin classes) :
    Program.read (q.direction tree a ends) w (pairCoord i j) =
      (decodeGauge a dictionary ends).dirReal j (q.address i).1 (addressKey dictionary (q.address i)) :=
  nativeDirection_at q.input tree w a ends dictionary unique q.address q.active q.radial h.faces h.active h.radial i j

private def castReal : Values (Owners rows classes) (Mat rows classes) :=
  tensorMap [m] =>
    letTensor x : Mat rows classes := ∑ᵀ (i,j) over [m[i,j] as a] => Expr.toReal a;
    yieldTensors [x]

private theorem castReal_at (m : Tensor (Owners rows classes)) (r : Fin rows) (c : Fin classes) :
    Program.read castReal m (pairCoord r c) = (m (pairCoord r c) : ℝ) := by
  change (∑ u : Coord [rows,classes], (m u : ℝ)*gate r (u 0)*gate c (u 1)) = _
  rw [sumMatrix]
  change (∑ i : Fin rows, ∑ j : Fin classes, (m (pairCoord i j) : ℝ)*gate r i*gate c j) = _
  simp [gate_eq,mul_ite]

private def castComplex : Values (Mat rows classes) (CMat rows classes) :=
  tensorMap [m] =>
    letTensor x : CMat rows classes := ∑ᵀ (i,j) over [m[i,j] as a] => Expr.pair a 0;
    yieldTensors [x]

open private gateC gateC_eq from Auxiliary.TreeGaugeKernel

private theorem castComplex_at (m : Tensor (Mat rows classes)) (r : Fin rows) (c : Fin classes) :
    Program.read castComplex m (pairCoord r c) = (m (pairCoord r c) : ℂ) := by
  change (∑ u : Coord [rows,classes], (↑(m u) : ℂ)*gateC r (u 0)*gateC c (u 1)) = _
  rw [sumMatrix]
  change (∑ i : Fin rows, ∑ j : Fin classes, (↑(m (pairCoord i j)) : ℂ)*gateC r i*gateC c j) = _
  simp [gateC_eq,mul_ite]

def Queries.complexDirection (q : Queries P rows terms keys) (tree : Values P (CVec total))
    (a : TreeGauge.Codes classes keys) (ends : Fin count → GaugeEndpoint classes keys) :
    Values P (CMat rows classes) :=
  (q.direction tree a ends).pipeMaps castComplex

theorem Queries.complexDirection_at (q : Queries P rows terms keys) (tree : Values P (CVec total))
    (w : Tensor P) (a : TreeGauge.Codes classes keys) (ends : Fin count → GaugeEndpoint classes keys)
    (dictionary : Fin keys → SkeletonKey) (unique : Function.Injective dictionary)
    (h : q.Matches w dictionary) (i : Fin rows) (j : Fin classes) :
    Program.read (q.complexDirection tree a ends) w (pairCoord i j) =
      (decodeGauge a dictionary ends).dir j (q.address i).1 (addressKey dictionary (q.address i)) := by
  rw [Queries.complexDirection,read_pipeMaps,castComplex_at,q.direction_at tree w a ends dictionary unique h]
  rfl

def incidenceMap (tree : Values P (CVec total)) (a : TreeGauge.Codes classes keys) :
    Values P (Mat classes classes) :=
  (tree.pipeMaps (Packed.intMatrix a.incidence)).pipeMaps castReal

theorem incidenceMap_at (tree : Values P (CVec total)) (a : TreeGauge.Codes classes keys)
    (w : Tensor P) (i j : Fin classes) :
    Program.read (incidenceMap tree a) w (pairCoord i j) = (a.incidence i j : ℝ) := by
  rw [incidenceMap,read_pipeMaps,read_pipeMaps,castReal_at]
  exact congrArg (fun x : ℤ => (x : ℝ)) (congrFun (intMatrix_read a.incidence (Program.read tree w)) (pairCoord i j))

private theorem matrix_ext {a b : Tensor (Mat rows cols)}
    (h : ∀ i j, a (pairCoord i j) = b (pairCoord i j)) : a = b := by
  funext o
  have ho : pairCoord (o 0) (o 1) = o := by
    funext j
    exact Fin.cases rfl (Fin.cases rfl (fun k => k.elim0)) j
  rw [← ho]
  exact h _ _

private theorem vector_ext {a b : Tensor (Vec rows)}
    (h : ∀ i, a (vecCoord i) = b (vecCoord i)) : a = b := by
  funext o
  have ho : vecCoord (o 0) = o := by
    funext j
    exact Fin.cases rfl (fun k => k.elim0) j
  rw [← ho]
  exact h _

variable {D : CellLayerData k C nE nM} {R : CellCalculus.CellCalculusEntry D}
  {s : TreeCandidate.Layout R} {c : Packed.Codes s}

/-- Use the physical moment maps for the incidence and pressure-unit checks. -/
def withPressureQueries (l : TreeCandidateGaugeProgram.Layout P s c)
    (inc : Queries P s.gaugeClasses incTerms s.keys)
    (cover : Queries P l.pressureRows coverTerms s.keys) :
    TreeCandidateGaugeProgram.Layout P s c :=
  { l with
    incidenceDirection := inc.direction l.tree c.gauge c.ends
    incidenceWeight := inc.input.top
    incidence := incidenceMap l.tree c.gauge
    coverDirection := cover.direction l.tree c.gauge c.ends
    coverMoment := cover.input.unit }

set_option maxHeartbeats 500000 in
theorem incidence_views (l : TreeCandidateGaugeProgram.Layout P s c)
    (inc : Queries P s.gaugeClasses incTerms s.keys) (cover : Queries P l.pressureRows coverTerms s.keys)
    (w : Tensor P) (unique : Function.Injective s.dictionary) (matched : inc.Matches w s.dictionary)
    (address : ∀ i, inc.address i = (c.gauge.labels i, some (c.gauge.deleted i)))
    (pressure : ∀ i, pressureZero (s.dictionary (c.gauge.deleted i)) = true) (ε : ℝ) :
    let l' := withPressureQueries l inc cover
    (reads w (.cons l'.incidenceDirection (.cons l'.incidenceWeight (.cons l'.incidence .nil)))).append
      (.cons (fun _ => ε) .nil) = TreeGauge.gaugeIncidenceArgs (TreeCandidateGaugeProgram.treeAt l' w).gauge ε := by
  intro l'
  let G := decodeGauge c.gauge s.dictionary c.ends
  let f := TreeGauge.incidenceFaces G
  have labels (i : Fin s.gaugeClasses) : (inc.address i).1 = (G.deletedKey i).1 := by rw [address]; rfl
  have keys (i : Fin s.gaugeClasses) : addressKey s.dictionary (inc.address i) = (G.deletedKey i).2 := by rw [address]; rfl
  have flags (i : Fin s.gaugeClasses) : pressureZero (G.deletedKey i).2 = true := pressure i
  have face : inc.input.Matches w f :=
    Eq.mp (congrArg (fun g => inc.input.Matches w g) (funext fun i => congrArg PressureFace.ofKey (keys i))) matched.faces
  have dir : Program.read (inc.direction l.tree c.gauge c.ends) w =
      pressureDirections G (fun i => (G.deletedKey i).1) f := by
    apply matrix_ext
    intro i j
    rw [inc.direction_at l.tree w c.gauge c.ends s.dictionary unique matched i j, labels, keys]
    have eq := pressureDirection_eq G (fun i => (G.deletedKey i).1) f i j
    have k : (f i).key = (G.deletedKey i).2 := PressureFace.ofKey_key _ (flags i)
    exact (eq.trans (congrArg (G.dirReal j (G.deletedKey i).1) k)).symm
  have wt : Program.read inc.input.top w = (fun u => (pressureEnds f (u 0)).1) := by
    apply vector_ext
    intro i
    exact (inc.input.top_at w f face i).trans (congrArg Prod.fst (pressureEnds_eq f i)).symm
  have raw : Program.read (incidenceMap l.tree c.gauge) w = fun u => (G.incidence (u 0) (u 1) : ℝ) :=
    matrix_ext (fun i j => incidenceMap_at l.tree c.gauge w i j)
  change .cons (Program.read (inc.direction l.tree c.gauge c.ends) w) (.cons (Program.read inc.input.top w)
    (.cons (Program.read (incidenceMap l.tree c.gauge) w) (.cons (fun _ => ε) .nil))) = TreeGauge.gaugeIncidenceArgs G ε
  erw [dir, wt, raw]
  rfl

set_option maxHeartbeats 500000 in
theorem cover_views (l : TreeCandidateGaugeProgram.Layout P s c)
    (inc : Queries P s.gaugeClasses incTerms s.keys) (cover : Queries P l.pressureRows coverTerms s.keys)
    (w : Tensor P) (unique : Function.Injective s.dictionary) (matched : cover.Matches w s.dictionary)
    (label : ∀ i, (cover.address i).1 = TreeGauge.rowLabel R (l.pressureRow.symm i).val)
    (key : ∀ i, addressKey s.dictionary (cover.address i) = TreeGauge.rowKey R (l.pressureRow.symm i).val) (ε : ℝ) :
    let l' := withPressureQueries l inc cover
    (reads w (.cons l'.coverDirection (.cons l'.coverMoment .nil))).append
      (.cons (fun _ => ε) .nil) = TreeGauge.gaugeCoverArgs (TreeCandidateGaugeProgram.treeAt l' w).gauge l'.pressureRow ε := by
  intro l'
  let G := decodeGauge c.gauge s.dictionary c.ends
  let p (i : Fin l.pressureRows) := TreeGauge.rowKey R (l.pressureRow.symm i).val
  let f (i : Fin l.pressureRows) := PressureFace.ofKey (p i)
  have face : cover.input.Matches w f :=
    Eq.mp (congrArg (fun g => cover.input.Matches w g) (funext fun i => congrArg PressureFace.ofKey (key i))) matched.faces
  have dir : Program.read (cover.direction l.tree c.gauge c.ends) w =
      pressureDirections G (fun i => TreeGauge.rowLabel R (l.pressureRow.symm i).val) f := by
    apply matrix_ext
    intro i j
    rw [cover.direction_at l.tree w c.gauge c.ends s.dictionary unique matched i j, label, key]
    let labelAt i := TreeGauge.rowLabel R (l.pressureRow.symm i).val
    have eq := pressureDirection_eq G labelAt f i j
    have k : (f i).key = p i := PressureFace.ofKey_key _ (l.pressureRow.symm i).property
    exact (eq.trans (congrArg (G.dirReal j (labelAt i)) k)).symm
  have moment : Program.read cover.input.unit w = (fun u => let ends := pressureEnds f (u 0); ends.1-ends.2) := by
    apply vector_ext
    intro i
    exact (cover.input.unit_at w f face i).trans
      (congrArg (fun q : ℝ × ℝ => q.1-q.2) (pressureEnds_eq f i)).symm
  change .cons (Program.read (cover.direction l.tree c.gauge c.ends) w) (.cons (Program.read cover.input.unit w)
    (.cons (fun _ => ε) .nil)) = TreeGauge.gaugeCoverArgs G l.pressureRow ε
  erw [dir, moment]
  rfl

end
end AlpogeBuckmaster.Translation.TreeGaugePhysical
