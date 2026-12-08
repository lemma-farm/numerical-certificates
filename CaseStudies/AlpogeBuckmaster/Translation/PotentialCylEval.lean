import Certificate.PotentialCylEval
import Translation.PotentialEntries
import Translation.PotentialCoordinates
import Translation.PotentialCyl
import Translation.JetSelected

namespace AlpogeBuckmaster.Translation.PotentialEvaluation

open NumericalCertificates RealNode Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape
open Breakdown.PotentialShape
open ShiftEnclosure (vectorTensor)
open private scalar_sum from Translation.PotentialCoordinates
open private addVectors from Certificate.PotentialCylEval
noncomputable section

set_option maxHeartbeats 850000

def sample (w : Tensor P) (σ : ℝ) (y : Space) : Tuple Tensor (Query P) :=
  .cons w (.cons (fun _ => σ) (.cons (vectorTensor y) .nil))

def prepared (w : Tensor P) (σ : ℝ) (y : Space) : Tuple Tensor (Prepared P) :=
  .cons w (.cons (fun _ => (pointPlane y).1) (.cons (fun _ => (pointPlane y).2)
    (.cons (fun _ => realCis (pointAngle y)) (.cons (fun _ => σ) .nil))))

theorem prepare_eval (w : Tensor P) (σ : ℝ) (y : Space) :
    (prepare P).eval (sample w σ y) = prepared w σ y := by
  simp only [prepare, TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval]
  change (((.cons w .nil : Tuple Tensor [P]).append (cylindricalCoords.eval (.cons (vectorTensor y) .nil))).append
    (.cons (a := R0) (fun _ => σ) .nil)) = _
  rw [cylindricalCoords_eval]
  rfl

private theorem tuple_one (xs : Tuple Tensor [Q]) : xs = .cons (xs.get .here) .nil := by
  cases xs with | cons _ tail =>
  cases tail
  rfl

private theorem scalar_one (xs : Tuple Tensor [Q]) (x : Scalar Q.kind)
    (h : ∀ o, xs.get .here o = x) : xs = .cons (fun _ => x) .nil := by
  rw [tuple_one xs]
  congr 1
  exact funext h

private def gate (i j : Fin n) : ℝ := ((if (i.val : ℤ)-j.val=0 then 1 else 0 : ℤ) : ℝ)

private theorem gate_eq (i j : Fin n) : gate i j = if i=j then 1 else 0 := by
  simp [gate,sub_eq_zero,Fin.ext_iff.symm, apply_ite]

theorem scaleMode_eval (phase amp : ℂ) (r : ℝ) (v : Space) (i : Fin 3) :
    (scaleMode.eval (.cons (fun _ => phase) (.cons (fun _ => amp)
      (.cons (fun _ => r) (.cons (vectorTensor v) .nil))))).get .here (vecCoord i) =
      (phase * (r : ℂ) * amp).re * v i := by
  let c := ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [], (phase * (r : ℂ) * amp).re
  change (∑ _ : Coord [], ∑ x : Coord [3], c * v (x 0) * gate i (x 0)) = _
  simp only [scalar_sum, c, sumVector]
  change (∑ j : Fin 3, (phase*(r : ℂ)*amp).re * v j * gate i j) = _
  simp [gate_eq,mul_ite]

private theorem addVectors_eval (v w : Tensor (Vec 3)) (i : Fin 3) :
    (addVectors.eval (.cons v (.cons w .nil))).get .here (vecCoord i) =
      v (vecCoord i) + w (vecCoord i) := by
  change (∑ a : Coord [3], ∑ b : Coord [3],
    (v a+w b)*gate i (a 0)*gate i (b 0)) = _
  simp_rw [sumVector]
  change (∑ a : Fin 3, ∑ b : Fin 3, (v (vecCoord a)+w (vecCoord b))*gate i a*gate i b) = _
  simp [gate_eq,mul_ite]

theorem sumVectors_eval (f : α → TensorMap Γ [Vec 3]) (is : List α) (env : Tuple Tensor Γ)
    (i : Fin 3) : ((sumVectors f is).eval env).get .here (vecCoord i) =
      (is.map fun x => ((f x).eval env).get .here (vecCoord i)).sum := by
  induction is with
  | nil => rfl
  | cons a is ih =>
    rw [sumVectors, TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval, tuple_one ((f a).eval env),
      tuple_one ((sumVectors f is).eval env)]
    change (addVectors.eval (.cons _ (.cons _ .nil))).get .here (vecCoord i) = _
    rw [addVectors_eval, ih]
    rfl

private theorem splineSample_eval (s : PotentialCyl.SplineLayout P) (w : Tensor P) (σ : ℝ) (y : Space)
    (r : ℝ) (validT : IsJetAxis (JetSpline.decode s.t s.x (PotentialEntry.read s.data w)).tAxis 0 r)
    (validX : IsJetAxis (JetSpline.decode s.t s.x (PotentialEntry.read s.data w)).xAxis (-r) r)
    (pos : 0 < r) (o : Coord []) :
    ((splineSample s 0 0).eval (prepared w σ y)).get .here o =
      (JetSpline.decode s.t s.x (PotentialEntry.read s.data w)).toSpline.evalHalf
        (pointPlane y).1 (pointPlane y).2 := by
  let v := PotentialEntry.read s.data w
  let H := JetSpline.decode s.t s.x v
  let u := pointPlane y
  obtain ⟨i,_,_,_⟩ := JetSpline.selected_cell s.t v 0 0 r 0 validT pos ⟨le_rfl,pos.le⟩
  have span : -r < r := by linarith
  obtain ⟨j,_,_,_⟩ := JetSpline.selected_cell s.x v (s.t.cells+1) (-r) r r validX span ⟨span.le,le_rfl⟩
  have pass := JetSpline.selectedDerivative_eval s.t s.x 0 0 v u.1 u.2
    (Nat.zero_lt_of_lt i.isLt) (Nat.zero_lt_of_lt j.isLt) validT.sorted validX.sorted
  simp only [splineSample, TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval]
  change ((JetSpline.selectedDerivative s.t s.x 0 0).eval
    ((s.data.eval (.cons w .nil)).append (.cons (a := R0) (fun _ => u.1)
      (.cons (a := R0) (fun _ => u.2) .nil)))).get .here o = _
  rw [tuple_one (s.data.eval _)]
  have ho : o = fun i => Fin.elim0 i := funext fun i => Fin.elim0 i
  rw [ho]
  exact pass

private theorem cylindricalTerm_eval (s : PotentialCyl.Layout P) (w : (PotentialCyl.certificate s).witness)
    (m : ℕ) (l : ℤ × ℤ) (hl : l ∈ (PotentialCyl.decode s w.val).labels) (a i : Fin 3) (σ : ℝ) (y : Space) :
    ((cylindricalTerm s m l a).eval (prepared w.val σ y)).get .here (vecCoord i) =
      (labelPhase m l σ (pointAngle y) * ((pointPlane y).1 : ℂ) *
        ((PotentialCyl.decode s w.val).amp l a).toSpline.evalHalf (pointPlane y).1 (pointPlane y).2).re *
        frameUnit (pointAngle y) a i := by
  let A := (PotentialCyl.decode s w.val).amp l a
  let r := PotentialCyl.meshValue s w.val
  let φ := labelPhase m l σ (pointAngle y)
  let value := A.toSpline.evalHalf (pointPlane y).1 (pointPlane y).2
  have h := PotentialCyl.decoded_valid s w
  have hp := h.support_lt.1.trans h.support_lt.2
  have amp : ((splineSample (s.amp l a) 0 0).eval (prepared w.val σ y)) = .cons (fun _ => value) .nil := by
    apply scalar_one
    intro o
    exact splineSample_eval (s.amp l a) w.val σ y r (h.axes l hl a).1 (h.axes l hl a).2 hp o
  have phase : (labelSample m l P).eval (prepared w.val σ y) = .cons (fun _ => φ) .nil := by
    apply scalar_one
    intro o
    simp only [labelSample, TensorMap.pipeMaps_eval]
    exact character_eval (labelTime l) (labelAzimuth m l) σ (pointAngle y) o
  have dir : (frameSample a P).eval (prepared w.val σ y) =
      .cons (vectorTensor (frameUnit (pointAngle y) a)) .nil := by
    rw [tuple_one ((frameSample a P).eval _)]
    congr 1
    funext u
    have hu : u = vecCoord (u 0) := by
      funext b
      exact Fin.cases rfl (fun c => Fin.elim0 c) b
    rw [hu]
    exact frame_eval a (pointAngle y) (u 0)
  simp only [cylindricalTerm, TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval, phase, amp, dir]
  exact scaleMode_eval φ value _ _ i

attribute [local irreducible] cylindricalTerm prepared

/-- The finite evaluator computes the actual decoded cylindrical pin
potential at every physical point, including at knots and on the axis. -/
theorem cylindricalField_eval (s : PotentialCyl.Layout P) (w : (PotentialCyl.certificate s).witness)
    (m : ℕ) (σ : ℝ) (y : Space) (i : Fin 3) :
    ((cylindricalField s m).eval (sample w.val σ y)).get .here (vecCoord i) =
      cylField m (PotentialCyl.decode s w.val) σ y i := by
  rw [cylindricalField, TensorMap.pipeMaps_eval, prepare_eval, sumVectors_eval]
  let labels := s.labels.toFinset
  let term (l : ℤ×ℤ) (a : Fin 3) :=
    (labelPhase m l σ (pointAngle y) * ((pointPlane y).1 : ℂ) *
      ((PotentialCyl.decode s w.val).amp l a).toSpline.evalHalf (pointPlane y).1 (pointPlane y).2).re *
      frameUnit (pointAngle y) a i
  have convert_terms :
      (((labels.toList.flatMap fun l => (List.finRange 3).map fun a => (l,a))).map
        (fun la : (ℤ×ℤ) × Fin 3 => ((cylindricalTerm s m la.1 la.2).eval (prepared w.val σ y)).get .here
          (vecCoord i))).sum =
      ((labels.toList.flatMap fun l => (List.finRange 3).map fun a => (l,a)).map
        (fun la : (ℤ×ℤ) × Fin 3 => term la.1 la.2)).sum := by
    apply congrArg (fun xs : List ℝ => xs.sum)
    apply List.map_congr_left
    intro x hx
    obtain ⟨l,hl,inList⟩ := List.mem_flatMap.mp hx
    obtain ⟨a,_,ha⟩ := List.mem_map.mp inList
    cases ha
    exact cylindricalTerm_eval s w m l (Finset.mem_toList.mp hl) a i σ y
  rw [convert_terms]
  have flatten (ls : List (ℤ×ℤ)) :
      ((ls.flatMap fun l => (List.finRange 3).map fun a => (l,a)).map
        (fun la : (ℤ×ℤ) × Fin 3 => term la.1 la.2)).sum =
          (ls.map (fun l => ∑ a : Fin 3, term l a)).sum := by
    induction ls with
    | nil => rfl
    | cons l ls ih =>
      simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, ih]
      congr 1
  rw [flatten, Finset.sum_map_toList]
  have hsum (F : (ℤ×ℤ) → Fin 3 → Space) :
      (∑ l ∈ labels, ∑ a, F l a) i = ∑ l ∈ labels, ∑ a, F l a i := by
    let p := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) i
    change p (∑ l ∈ labels, ∑ a, F l a) = _
    rw [map_sum]
    simp_rw [map_sum]
    rfl
  let F (l : ℤ×ℤ) (a : Fin 3) :=
    (labelPhase m l σ (pointAngle y) * ((pointPlane y).1 : ℂ) *
      ((PotentialCyl.decode s w.val).amp l a).toSpline.evalHalf (pointPlane y).1 (pointPlane y).2).re •
      frameUnit (pointAngle y) a
  change (∑ l ∈ labels, ∑ a, term l a) = (∑ l ∈ labels, ∑ a, F l a) i
  rw [hsum F]
  rfl

end
end AlpogeBuckmaster.Translation.PotentialEvaluation
