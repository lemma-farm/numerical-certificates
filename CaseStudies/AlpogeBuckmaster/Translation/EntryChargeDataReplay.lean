import Auxiliary.EntryChargeDataField

namespace AlpogeBuckmaster.Translation.EntryChargeData
open NumericalCertificates RealNode
noncomputable section

/-- Evaluate a shared corner field on the four physical walls drawn from the witness. -/
def fieldOnInput (row : Fin classes) (field : Fin 7)
    (corners : TensorMap [P] [CornerTable classes]) (walls : TensorMap [P] [R0,R0,R0,R0]) :
    TensorMap [P,R0,R0] [R0] :=
  let data : TensorMap [P,R0,R0] [P] := tensorMap [w,_r,_z] => yieldTensors [w]
  let point : TensorMap [P,R0,R0] [R0,R0] := tensorMap [_w,r,z] => yieldTensors [r,z]
  TensorMap.pipeMaps (TensorMap.pairMaps (TensorMap.pipeMaps data (TensorMap.pairMaps corners walls)) point)
    (fieldMap classes row field)

theorem fieldOnInput_eval (row : Fin classes) (field : Fin 7)
    (corners : TensorMap [P] [CornerTable classes]) (walls : TensorMap [P] [R0,R0,R0,R0])
    (w : Tensor P) (a : Tensor (CornerTable classes)) (r₁ r₂ z₁ z₂ : ℝ) (p : ℝ × ℝ)
    (source : corners.eval (.cons w .nil) = .cons a .nil)
    (endpoints : walls.eval (.cons w .nil) = .cons (fun _ => r₁) (.cons (fun _ => r₂)
      (.cons (fun _ => z₁) (.cons (fun _ => z₂) .nil)))) :
    (fieldOnInput row field corners walls).eval (.cons w (.cons (fun _ => p.1) (.cons (fun _ => p.2) .nil))) =
      .cons (fun _ => fieldValue a row field r₁ r₂ z₁ z₂ p) .nil := by
  simp only [fieldOnInput, TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval]
  change (fieldMap classes row field).eval
    (((corners.eval (.cons w .nil)).append (walls.eval (.cons w .nil))).append
      (.cons (fun _ => p.1) (.cons (fun _ => p.2) .nil))) = _
  rw [source, endpoints]
  change (fieldMap classes row field).eval (fieldArgs a r₁ r₂ z₁ z₂ p) = _
  generalize same : (fieldMap classes row field).eval (fieldArgs a r₁ r₂ z₁ z₂ p) = out
  cases out with | cons v tail =>
  cases tail
  congr 1
  funext o
  have value := fieldMap_eval a row field r₁ r₂ z₁ z₂ p o
  rwa [same] at value

/-- The product, gradient, and balancing length in the scalar leaf comparison. -/
def leafFieldsOnInput (row : Fin classes) (corners : TensorMap [P] [CornerTable classes])
    (walls : TensorMap [P] [R0,R0,R0,R0]) : TensorMap [P,R0,R0] [R0,R0,R0] :=
  TensorMap.pairMaps (fieldOnInput row 1 corners walls)
    (TensorMap.pairMaps (fieldOnInput row 2 corners walls) (fieldOnInput row 3 corners walls))

theorem leafFieldsOnInput_eval (row : Fin classes) (corners : TensorMap [P] [CornerTable classes])
    (walls : TensorMap [P] [R0,R0,R0,R0]) (w : Tensor P) (a : Tensor (CornerTable classes))
    (r₁ r₂ z₁ z₂ : ℝ) (p : ℝ × ℝ) (source : corners.eval (.cons w .nil) = .cons a .nil)
    (endpoints : walls.eval (.cons w .nil) = .cons (fun _ => r₁) (.cons (fun _ => r₂)
      (.cons (fun _ => z₁) (.cons (fun _ => z₂) .nil)))) :
    (leafFieldsOnInput row corners walls).eval (.cons w (.cons (fun _ => p.1) (.cons (fun _ => p.2) .nil))) =
      .cons (fun _ => fieldValue a row 1 r₁ r₂ z₁ z₂ p) (.cons (fun _ => fieldValue a row 2 r₁ r₂ z₁ z₂ p)
        (.cons (fun _ => fieldValue a row 3 r₁ r₂ z₁ z₂ p) .nil)) := by
  simp only [leafFieldsOnInput, TensorMap.pairMaps_eval,
    fieldOnInput_eval _ _ corners walls w a r₁ r₂ z₁ z₂ p source endpoints, Tuple.append]

private def packModeFields : TensorMap [R0,R0,R0,R0] [Vec 4] :=
  tensorMap [curl, product, gradient, length] =>
    letTensor fields : Vec 4 := ∑ᵀ (i) over [curl, product, gradient, length] =>
      δ[i,0]*curl + δ[i,1]*product + δ[i,2]*gradient + δ[i,3]*length;
    yieldTensors [fields]

/-- Evaluate the paper's four mode charges in curl, product, gradient, and length order. -/
def modeFieldsOnInput (row : Fin classes) (corners : TensorMap [P] [CornerTable classes])
    (walls : TensorMap [P] [R0,R0,R0,R0]) : TensorMap [P,R0,R0] [Vec 4] :=
  TensorMap.pipeMaps (TensorMap.pairMaps (fieldOnInput row 0 corners walls) (leafFieldsOnInput row corners walls))
    packModeFields

private def gate (i : Fin 4) (j : ℤ) : ℝ := ((if (i.val : ℤ)-j=0 then 1 else 0 : ℤ) : ℝ)

private theorem packModeFields_eval (a b c d : ℝ) :
    packModeFields.eval (.cons (fun _ => a) (.cons (fun _ => b) (.cons (fun _ => c) (.cons (fun _ => d) .nil)))) =
      .cons (fun o => ![a,b,c,d] (o 0)) .nil := by
  change Tuple.cons (F := Tensor) (a := Vec 4) (fun o =>
    gate (o 0) 0 * a + gate (o 0) 1 * b + gate (o 0) 2 * c + gate (o 0) 3 * d + 0 + 0 + 0 + 0) .nil = _
  congr 1
  funext o
  simp only [add_zero]
  have packed (i : Fin 4) : gate i 0 * a + gate i 1 * b + gate i 2 * c + gate i 3 * d = ![a,b,c,d] i := by
    fin_cases i <;> norm_num [gate]
  exact packed (o 0)

theorem modeFieldsOnInput_eval (row : Fin classes) (corners : TensorMap [P] [CornerTable classes])
    (walls : TensorMap [P] [R0,R0,R0,R0]) (w : Tensor P) (a : Tensor (CornerTable classes))
    (r₁ r₂ z₁ z₂ : ℝ) (p : ℝ × ℝ) (source : corners.eval (.cons w .nil) = .cons a .nil)
    (endpoints : walls.eval (.cons w .nil) = .cons (fun _ => r₁) (.cons (fun _ => r₂)
      (.cons (fun _ => z₁) (.cons (fun _ => z₂) .nil)))) :
    (modeFieldsOnInput row corners walls).eval (.cons w (.cons (fun _ => p.1) (.cons (fun _ => p.2) .nil))) =
      .cons (fun o => ![fieldValue a row 0 r₁ r₂ z₁ z₂ p, fieldValue a row 1 r₁ r₂ z₁ z₂ p,
        fieldValue a row 2 r₁ r₂ z₁ z₂ p, fieldValue a row 3 r₁ r₂ z₁ z₂ p] (o 0)) .nil := by
  simp only [modeFieldsOnInput, TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval,
    fieldOnInput_eval row 0 corners walls w a r₁ r₂ z₁ z₂ p source endpoints,
    leafFieldsOnInput_eval row corners walls w a r₁ r₂ z₁ z₂ p source endpoints, Tuple.append, packModeFields_eval]

end
end AlpogeBuckmaster.Translation.EntryChargeData
