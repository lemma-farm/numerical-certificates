import Auxiliary.Displacement
import Auxiliary.ShiftMesh

namespace AlpogeBuckmaster.Translation.ShiftEnclosure
open NumericalCertificates RealNode
noncomputable section

def vectorTensor (x : Space3) : Tensor (Vec 3) := fun u => x (u 0)

private theorem coord_eta (u : Coord [3]) : vecCoord (u 0) = u := by
  funext i
  exact Fin.cases rfl (fun j => Fin.elim0 j) i

/-- The actual position program reads the shared positive step and emits the
base point, the displaced endpoint, and the Euclidean length of the displacement. -/
theorem positions_eval (s : Layout) (w : Tensor (Data s)) (ε σ : Tensor R0)
    (z : Tensor (Vec s.chart.parameters)) (y seed : Space3) :
    let inputs : Tuple Tensor (Data s :: Tests s) := Tuple.cons w (.cons ε (.cons z (.cons σ
      (.cons (vectorTensor y) (.cons (vectorTensor seed) .nil)))))
    let h := displacement (packedEntry w 0 (offStep s)) seed
    (positions s).eval inputs =
      .cons (vectorTensor y) (.cons (vectorTensor (y+h)) (.cons (fun _ => ‖h‖) .nil)) := by
  intro inputs h
  let source : Slot (Data s :: Tests s) (Vec 3) := .next (.next (.next (.next (.next .here))))
  let base : Slot (Data s :: Tests s) (Vec 3) := .next (.next (.next (.next .here)))
  let rad := (readAt (.here : Slot (Data s :: Tests s) _) (offStep s)).eval inputs
  let env₁ := Tuple.cons (F := Tensor) (a := R0) rad inputs
  let sq := (normSq (.next source)).eval env₁
  let env₂ := Tuple.cons (F := Tensor) (a := R0) sq env₁
  let step := (displacementStep (.next (.next source)) .here (.next .here)).eval env₂
  let env₃ := Tuple.cons (F := Tensor) (a := Vec 3) step env₂
  let endpt := (endpoint (.next (.next (.next base))) .here).eval env₃
  let env₄ := Tuple.cons (F := Tensor) (a := Vec 3) endpt env₃
  let lenSq := (normSq (.next .here)).eval env₄
  have hd (u : Coord []) : rad u = packedEntry w 0 (offStep s) :=
    readAt_eval (.here : Slot (Data s :: Tests s) _) (offStep s) inputs u
  have stepEq (u : Coord [3]) : step u = h (u 0) := by
    rw [← coord_eta u]
    apply displacement_after_normSq (.next source) (.here : Slot (R0 :: Data s :: Tests s) R0) env₁
    · intro _; rfl
    · exact hd
  have endEq : endpt = vectorTensor (y+h) := by
    funext u
    rw [← coord_eta u]
    apply endpoint_eval (.next (.next (.next base))) .here env₃
    · intro _; rfl
    · exact stepEq
  have lenEq (u : Coord []) : lenSq u = ‖h‖^2 :=
    normSq_eval (.next .here) env₄ h stepEq u
  change Tuple.cons (F := Tensor) (a := Vec 3) (vectorTensor y) (.cons (a := Vec 3) endpt
    (.cons (a := R0) (fun _ => ∑ u : Coord [], Real.sqrt (lenSq u)) .nil)) = _
  rw [endEq]
  simp [lenEq, Real.sqrt_sq (norm_nonneg h), Coord]

end
end AlpogeBuckmaster.Translation.ShiftEnclosure
