import Certificate.PairSurrogateNative
import Translation.PairSurrogatePolynomial
import Translation.CellLeafQuery
import Auxiliary.FarFieldValues
import Auxiliary.ComplexCoordinates

namespace AlpogeBuckmaster.Translation.PairSurrogate.Native

open NumericalCertificates RealNode ComplexNode FourierReference TensorMap
open Breakdown Breakdown.CertCell AssemblyGamma
open Breakdown.CellCert.CellAnalysis (CellBox)
open ComplexNode.CoordinateEvaluation
open WeightEnclosure (flattenGrad)
open private secantResidual_mem from Translation.PairSurrogateActuator

noncomputable section

def inputs (u v q ε : ℝ) : Tuple Tensor Tests :=
  .cons (fun _ => u) (.cons (fun _ => v) (.cons (fun _ => q) (.cons (fun _ => ε) .nil)))

def read (m : TensorMap [P] [Q]) (w : Tensor P) : Tensor Q :=
  (m.eval (.cons w .nil)).get .here

def scalar (m : TensorMap [P] [R0]) (w : Tensor P) : ℝ :=
  read m w (fun j => Fin.elim0 j)

theorem read_eval (m : TensorMap [P] [Q]) (w : Tensor P) :
    m.eval (.cons w .nil) = .cons (read m w) .nil := by
  unfold read
  generalize m.eval (.cons w .nil) = t
  cases t with | cons field tail => cases tail; rfl

theorem scalar_eval (m : TensorMap [P] [R0]) (w : Tensor P) :
    m.eval (.cons w .nil) = .cons (fun _ => scalar m w) .nil := by
  rw [read_eval]
  apply congrArg (fun a : Tensor R0 => Tuple.cons a .nil)
  funext o
  exact congrArg (read m w) (funext fun j => Fin.elim0 j)

theorem premise_mem (w : Tensor P) (u v q ε : ℝ) (hq : 0 < q) (he : 0 < ε) :
    (premise P).Mem w (inputs u v q ε) := by
  exact ⟨fun _ => he, fun _ => hq, trivial⟩

private theorem fold_mem (w : Tensor P) (x : Tuple Tensor Tests) (tests : List (Region P Tests))
    (h : (tests.foldr Region.inter ⟨[],.ret .nil⟩).Mem w x)
    (test : Region P Tests) (mem : test ∈ tests) : test.Mem w x := by
  induction tests with
  | nil => simp at mem
  | cons head rest ih =>
    obtain ⟨pass, more⟩ := (Region.inter_mem _ _ _ _).mp h
    rcases List.mem_cons.mp mem with same | some
    · exact same ▸ pass
    · exact ih more some

theorem project (tests : List (Region P Tests)) (w : (certificate tests).witness)
    (test : Region P Tests) (mem : test ∈ tests) (u v q ε : ℝ) (hq : 0 < q) (he : 0 < ε) :
    test.Mem w.val (inputs u v q ε) :=
  fold_mem w.val _ tests (w.property _ (premise_mem w.val u v q ε hq he)) test mem

theorem query_eval (walls : TensorMap [P] [Vec 4]) (w : Tensor P) (u v q ε : ℝ) :
    let p := CellLeafQuery.point (CellLeafQuery.decodeBox walls w) u v
    (query walls).eval (.cons w (inputs u v q ε)) =
      .cons (fun _ => p.1) (.cons (fun _ => p.2) .nil) := by
  intro p
  simp only [query, pipeMaps_eval, pairMaps_eval]
  let trim : TensorMap [R0,R0,R0] [R0,R0] := .ret (.cons .here (.cons (.next .here) .nil))
  change trim.eval ((CellLeafQuery.query walls).eval (.cons w (CellLeafQuery.seeds u v))) = _
  rw [CellLeafQuery.query_eval]
  rfl

theorem step_eval (radius : TensorMap [P] [R0]) (w : Tensor P) (u v q ε : ℝ) :
    (step radius).eval (.cons w (inputs u v q ε)) = .cons (fun _ => scalar radius w * (q/(1+q))) .nil := by
  simp only [step, pipeMaps_eval, pairMaps_eval]
  rw [show (base P).eval (.cons w (inputs u v q ε)) = .cons w .nil from rfl, scalar_eval]
  apply congrArg (fun a : Tensor R0 => Tuple.cons a .nil)
  funext o
  change (∑ _ : Coord [], ∑ _ : Coord [], scalar radius w * (q/(1+q))) = _
  simp only [sum_scalar]

private theorem position_eval (p : ℝ × ℝ) :
    position.eval (.cons (fun _ => p.1) (.cons (fun _ => p.2) .nil)) =
      .cons (fun _ => 0) (.cons (ShiftEnclosure.vectorTensor (planePoint p)) .nil) := by
  simp only [position, pairMaps_eval, pipeMaps_eval]
  change (Tuple.cons (F := Tensor) (a := R0) (fun _ => 0) .nil).append
    ((FarField.planePointMap R0).eval (FarField.planeInput (fun _ => 0) p)) = _
  rw [FarField.planePointMap_eval]
  rfl

theorem point_eval (field : TensorMap [P] [Q]) (walls : TensorMap [P] [Vec 4])
    (radius : TensorMap [P] [R0]) (w : Tensor P) (u v q ε : ℝ) :
    let p := CellLeafQuery.point (CellLeafQuery.decodeBox walls w) u v
    (point field walls radius).eval (.cons w (inputs u v q ε)) =
      incrementInputs (read field w) 0 (planePoint p) (scalar radius w*(q/(1+q))) := by
  intro p
  simp only [point, pipeMaps_eval, pairMaps_eval, query_eval, position_eval, step_eval]
  change ((field.eval (.cons w .nil)).append
    (.cons (a := R0) (fun _ => 0) (.cons (ShiftEnclosure.vectorTensor (planePoint p)) .nil))).append
      (.cons (a := R0) (fun _ => scalar radius w * (q/(1+q))) .nil) = _
  rw [read_eval]
  rfl

theorem source_eval (target : TensorMap [P] [PolynomialCoefficients 9 d])
    (envelope : TensorMap [P] [PolynomialCoefficients 1 e]) (walls : TensorMap [P] [Vec 4])
    (radius curvature : TensorMap [P] [R0]) (w : Tensor P) (u v q ε : ℝ) :
    let p := CellLeafQuery.point (CellLeafQuery.decodeBox walls w) u v
    (source target envelope walls radius curvature).eval (.cons w (inputs u v q ε)) =
      polynomialArguments (read target w) (read envelope w) p (scalar radius w*(q/(1+q))) (scalar curvature w) ε := by
  intro p
  simp only [source, pipeMaps_eval, pairMaps_eval, query_eval, step_eval]
  have parent : (base P).eval (.cons w (inputs u v q ε)) = .cons w .nil := rfl
  rw [parent, read_eval target, read_eval envelope, scalar_eval curvature]
  rfl

variable {D : CellLayerData k C nE nM}

set_option maxHeartbeats 1000000 in
theorem secantChecks_of_projection (tests : List (Region P Tests)) (w : (certificate tests).witness)
    (s : Sampler D) (A : Profiles D d) (K : Fin D.mesh.count) (i : Fin k) (ι : AssemblyGamma.Label) (E : Poly)
    (field : TensorMap [P] [s.payload i]) (target : TensorMap [P] [PolynomialCoefficients 9 d])
    (envelope : TensorMap [P] [PolynomialCoefficients 1 e]) (walls : TensorMap [P] [Vec 4])
    (radius curvature : TensorMap [P] [R0])
    (pass : row (s.velocity i ι) field target envelope walls radius curvature ∈ tests)
    (sameBox : CellLeafQuery.decodeBox walls w.val = D.mesh.box K)
    (sameActuator : read field w.val = s.data i)
    (sameTarget : read target w.val = actuatorCoefficients A K i ι)
    (sameEnvelope : ∀ p, polyTensorAt (read envelope w.val) p 0 = atPoint p E) :
    SecantChecks s A K i ι E (scalar radius w.val) (scalar curvature w.val) := by
  intro p hp h hh ε he
  have cover : p ∈ (CellLeafQuery.decodeBox walls w.val).rect := by rw [sameBox]; exact hp
  obtain ⟨u,v,hp⟩ := CellLeafQuery.exists_point _ cover
  let R := scalar radius w.val
  have gap : 0 < R-h := sub_pos.mpr hh.2
  let q := h/(R-h)
  have hq : 0 < q := div_pos hh.1 gap
  have eq : scalar radius w.val * (q/(1+q)) = h := by
    change R*(q/(1+q)) = h
    have den : 1+q ≠ 0 := ne_of_gt (by linarith [hq])
    rw [← mul_div_assoc]
    apply (div_eq_iff den).2
    dsimp [q]
    field_simp [gap.ne'] <;> ring
  have pRead := point_eval field walls radius w.val u v q ε
  simp only [hp, sameActuator, eq] at pRead
  have sRead := source_eval target envelope walls radius curvature w.val u v q ε
  simp only [hp, sameTarget, eq] at sRead
  let bound := polynomialAllowance d e (source target envelope walls radius curvature)
  have bRead := polynomialAllowance_eval _ _ _ _ _ _ _ _ sRead
  rw [actuatorCoefficients_at, sameEnvelope] at bRead
  have r := project tests w _ pass u v q ε hq he
  unfold row at r
  let t := flattenGrad (fun c => A.decode K (.inl i) ι p c.1 c.2)
  let f (j : Fin 9) := s.secant i ι p h j - (h : ℂ) * t j
  exact (secantResidual_mem f _ _ _ _).2 ((secantRow_mem_iff s i ι p t _ h _ ε
    (point field walls radius) bound w.val (inputs u v q ε) pRead bRead).1 r)

end
end AlpogeBuckmaster.Translation.PairSurrogate.Native
