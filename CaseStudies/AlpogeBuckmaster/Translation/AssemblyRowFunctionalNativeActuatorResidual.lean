import Translation.AssemblyRowFunctionalNativeActuatorProgram
import Translation.AssemblyRowFunctionalNativeGroups

namespace AlpogeBuckmaster.Translation.AssemblyRows.NativeProgram
open NumericalCertificates RealNode ComplexNode Breakdown Breakdown.CertCell Breakdown.CellCert.CellAnalysis
open CellPolynomials TensorMap
set_option maxHeartbeats 800000
open ComplexNode.CoordinateEvaluation (sum_scalar gate_cast)
noncomputable section

private abbrev gateC {n : ℕ} (i j : Fin n) : ℂ :=
  (ComplexNode.CoordinateEvaluation.gate i j : ℂ)

def vectorAt (map : TensorMap Γ [CVec 3]) (env : Tuple Tensor Γ) (j : Fin 3) : ℂ :=
  (map.eval env).get .here (vecCoord j)

private theorem vector_eval (map : TensorMap Γ [CVec 3]) (env : Tuple Tensor Γ) :
    map.eval env = .cons (fun o => vectorAt map env (o 0)) .nil := by
  unfold vectorAt
  generalize map.eval env = x
  cases x with
  | cons a xs =>
    cases xs
    apply congrArg (fun y : Tensor (CVec 3) => Tuple.cons y .nil)
    funext o
    have eta : vecCoord (o 0) = o := by
      funext j
      exact Fin.cases rfl (fun q => q.elim0) j
    exact congrArg a eta.symm

private theorem sub_at (a b : Tensor (CVec 3)) (j : Fin 3) :
    vectorAt subtract (.cons a (.cons b .nil)) j = a (vecCoord j) - b (vecCoord j) := by
  change (∑ u : Coord [3], ∑ v : Coord [3], (a u - b v) * gateC j (u 0) * gateC j (v 0)) = _
  simp_rw [sumVector]
  change (∑ r : Fin 3, ∑ s : Fin 3, (a (vecCoord r) - b (vecCoord s)) * gateC j r * gateC j s) = _
  simp [gate_cast, mul_ite]

theorem difference_at (exact model : TensorMap (P :: Tests) [CVec 3]) (env : Tuple Tensor (P :: Tests))
    (j : Fin 3) :
    vectorAt (difference exact model) env j = vectorAt exact env j - vectorAt model env j := by
  unfold vectorAt difference
  rw [pipeMaps_eval, pairMaps_eval, vector_eval exact, vector_eval model]
  exact sub_at (fun o => vectorAt exact env (o 0)) (fun o => vectorAt model env (o 0)) j

private theorem add_at (a b : Tensor (CVec 3)) (j : Fin 3) :
    vectorAt add (.cons a (.cons b .nil)) j = a (vecCoord j) + b (vecCoord j) := by
  change (∑ u : Coord [3], ∑ v : Coord [3], (a u + b v) * gateC j (u 0) * gateC j (v 0)) = _
  simp_rw [sumVector]
  change (∑ r : Fin 3, ∑ s : Fin 3, (a (vecCoord r) + b (vecCoord s)) * gateC j r * gateC j s) = _
  simp [gate_cast, mul_ite]

private theorem scale_at (a : Tensor (CVec 3)) (b : ℂ) (j : Fin 3) :
    vectorAt scale (.cons a (.cons (fun _ => b) .nil)) j = b * a (vecCoord j) := by
  change (∑ u : Coord [3], ∑ _ : Coord [], (b * a u) * gateC j (u 0)) = _
  simp only [sum_scalar, sumVector]
  change (∑ r : Fin 3, (b * a (vecCoord r)) * gateC j r) = _
  simp [gate_cast, mul_ite]

theorem groupWave_at (m : ℕ) (ι : InstanceModel.Label) (sample : TensorMap (P :: Tests) [CVec 3])
    (w : Tensor P) (u v σ θ ε : ℝ) (j : Fin 3) :
    vectorAt (groupWave m ι sample) (.cons w (inputs u v σ θ ε)) j =
      labelPhase m ι σ θ * vectorAt sample (.cons w (inputs u v σ θ ε)) j := by
  unfold vectorAt groupWave
  rw [pipeMaps_eval, pairMaps_eval, pipeMaps_eval, phases_eval, InstanceModel.phaseValue_eval,
    vector_eval sample (.cons w (inputs u v σ θ ε))]
  have h := scale_at (fun o => vectorAt sample (.cons w (inputs u v σ θ ε)) (o 0))
    (labelPhase m ι σ θ) j
  simpa only [vectorAt, Tuple.get, Tuple.append] using h

theorem groupSum_at (terms : List (TensorMap (P :: Tests) [CVec 3]))
    (env : Tuple Tensor (P :: Tests)) (j : Fin 3) :
    vectorAt (groupSum terms) env j = (terms.map fun term => vectorAt term env j).sum := by
  induction terms with
  | nil => rfl
  | cons head tail ih =>
    rw [List.map_cons, List.sum_cons, ← ih]
    unfold groupSum
    change vectorAt ((head.pairMaps (groupSum tail)).pipeMaps add) env j = _
    unfold vectorAt
    rw [pipeMaps_eval, pairMaps_eval, vector_eval head, vector_eval (groupSum tail)]
    exact add_at _ _ j

private theorem absCap_eval (b : ℝ) :
    absCap.eval (.cons (fun _ => b) .nil) = .cons (fun _ => |b|) .nil := by
  change (Tuple.cons (F := Tensor) (a := R0) (fun _ => ∑ _ : Coord [], Real.sqrt (b ^ 2)) .nil) = _
  simp only [sum_scalar, Real.sqrt_sq_eq_abs]

theorem groupCheck_mem (terms : List (TensorMap (P :: Tests) [CVec 3])) (cap : TensorMap [P] [R0])
    (w : Tensor P) (u v σ θ ε : ℝ) :
    (groupCheck terms cap).Mem w (inputs u v σ θ ε) ↔
      allPositive [[]] ((WeightEnclosure.amplitudeRows 3).eval (WeightEnclosure.amplitudeArguments
        (vectorAt (groupSum terms) (.cons w (inputs u v σ θ ε))) |scalar cap w| ε)) := by
  unfold groupCheck WeightEnclosure.amplitudeCheck Region.Mem
  simp only [pipeMaps_eval, pairMaps_eval]
  rw [show (base P).eval (.cons w (inputs u v σ θ ε)) = .cons w .nil from rfl, scalar_eval, absCap_eval,
    vector_eval]
  rfl

private theorem absolute_eval (q : ℂ) :
    absolute.eval (.cons (fun _ => q) .nil) = .cons (fun _ => ‖q‖) .nil := by
  change (Tuple.cons (F := Tensor) (a := R0) (fun _ => ∑ _ : Coord [], Real.sqrt (q.re ^ 2 + q.im ^ 2)) .nil) = _
  simp only [sum_scalar, Complex.norm_def, Complex.normSq_apply, pow_two]

theorem pointCheck_mem (diff : TensorMap (P :: Tests) [CVec 3]) (walls : TensorMap [P] [Vec 4])
    (envelope : TensorMap [P] [CMat (d+1) (d+1)]) (w : Tensor P) (u v σ θ ε : ℝ) :
    let box := CellLeafQuery.decodeBox walls w
    let p := CellLeafQuery.point box u v
    (pointCheck diff walls envelope).Mem w (inputs u v σ θ ε) ↔
      allPositive [[]] ((WeightEnclosure.amplitudeRows 3).eval (WeightEnclosure.amplitudeArguments
        (vectorAt diff (.cons w (inputs u v σ θ ε))) ‖(decodeCellPoly d (read envelope w)).eval box p‖ ε)) := by
  intro box p
  unfold pointCheck WeightEnclosure.amplitudeCheck Region.Mem
  simp only [pipeMaps_eval, pairMaps_eval]
  rw [vector_eval]
  have eq : (envelopeValue walls envelope).eval (.cons w (inputs u v σ θ ε)) =
      .cons (fun _ => (decodeCellPoly d (read envelope w)).eval box p) .nil := by
    generalize h : (envelopeValue walls envelope).eval (.cons w (inputs u v σ θ ε)) = y
    cases y with
    | cons data tail =>
      cases tail
      apply congrArg (fun v : Tensor C0 => Tuple.cons v .nil)
      funext o
      have eq := envelopeValue_at walls envelope w u v σ θ ε o
      rw [h] at eq
      exact eq
  rw [eq, absolute_eval]
  rfl

private theorem asRow_at (a : Tensor (CVec 3)) (j : Fin 3) :
    (asRow.eval (.cons a .nil)).get .here (pairCoord 0 j) = a (vecCoord j) := by
  change (∑ u : Coord [3], a u * gateC j (u 0)) = _
  rw [sumVector]
  change (∑ r : Fin 3, a (vecCoord r) * gateC j r) = _
  simp [gate_cast, mul_ite]

private theorem asRow_eval (a : Tensor (CVec 3)) :
    asRow.eval (.cons a .nil) = .cons (fun o => a (vecCoord (o 1))) .nil := by
  generalize h : asRow.eval (.cons a .nil) = out
  cases out with
  | cons t tail =>
    cases tail
    apply congrArg (fun y : Tensor (CMat 1 3) => Tuple.cons y .nil)
    funext o
    have idx : pairCoord 0 (o 1) = o := by
      funext j
      refine Fin.cases ?_ (fun j => Fin.cases rfl (fun t => t.elim0) j) j
      change (0 : Fin 1) = (o 0 : Fin 1)
      exact Subsingleton.elim _ _
    have eq := asRow_at a (o 1)
    rw [h, idx] at eq
    exact eq

theorem offCheck_mem (diff : TensorMap (P :: Tests) [CVec 3]) (w : Tensor P) (u v σ θ ε : ℝ) :
    (offCheck diff).Mem w (inputs u v σ θ ε) ↔
      allPositive [[1,3]] ((TreeGauge.zeroEntries 1 3).eval
        (.cons (fun o : Coord [1,3] => vectorAt diff (.cons w (inputs u v σ θ ε)) (o 1))
          (.cons (fun _ => ε) .nil))) := by
  unfold offCheck Region.Mem
  simp only [pairMaps_eval, pipeMaps_eval]
  rw [vector_eval, asRow_eval]
  rfl

end
end AlpogeBuckmaster.Translation.AssemblyRows.NativeProgram
