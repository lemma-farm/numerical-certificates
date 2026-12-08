import Certificate.WeightEnclosureFrames
import Translation.InstanceDataFrames
import Translation.ShapeValues

namespace AlpogeBuckmaster.Translation.WeightEnclosure
open NumericalCertificates RealNode ComplexNode InstanceData
open TensorMap (pipeMaps_eval pairMaps_eval)
noncomputable section

private theorem frameProduct_eval (w : Tensor (CVec width)) (q : Fin k → ℝ)
    (address : Fin width) (j : Fin k) :
    (frameProduct address j).eval (.cons w (.cons (fun u => q (u 0)) .nil)) =
      .cons (fun _ => (w (vecCoord address)).re*q j) .nil := by
  let env : Tuple Tensor [CVec width,Vec k] := .cons w (.cons (fun u => q (u 0)) .nil)
  let a := (CellRows.endpoint (.here : Slot [CVec width,Vec k] _) address).eval env
  let x := (ShiftEnclosure.readAt (.next .here : Slot [CVec width,Vec k] _) j).eval env
  have ha (o : Coord []) : a o = (w (vecCoord address)).re := CellRows.endpoint_eval _ env _ o
  have hx (o : Coord []) : x o = q j := by
    rw [show x o = ShiftEnclosure.packedEntry (fun u => q (u 0)) 0 j from ShiftEnclosure.readAt_eval _ _ env o,
      ShiftEnclosure.packedEntry,Nat.zero_add,dite_eq_left j.isLt]
    rfl
  change Tuple.cons (F := Tensor) (a := R0) (fun _ => ∑ p : Coord [], ∑ t : Coord [], a p*x t) .nil = _
  simp [ha,hx,Coord]

private theorem addScalars_eval (a b : ℝ) :
    addScalars.eval (.cons (fun _ => a) (.cons (fun _ => b) .nil)) = .cons (fun _ => a+b) .nil := by
  change Tuple.cons (F := Tensor) (a := R0) (fun _ => ∑ _ : Coord [], ∑ _ : Coord [], (a+b)) .nil = _
  simp [Coord]

theorem affineFrame_eval (f : FrameLayout width k n) (i : Fin n) (w : Tensor (CVec width)) (q : Fin k → ℝ) :
    (affineFrame f i).eval (.cons w (.cons (fun u => q (u 0)) .nil)) =
      .cons (fun _ => frameAt f w q i) .nil := by
  let env : Tuple Tensor [CVec width,Vec k] := .cons w (.cons (fun u => q (u 0)) .nil)
  let centre := (w (vecCoord (f i (Fin.last k)))).re
  let g (j : Fin k) := (w (vecCoord (f i j.castSucc))).re*q j
  have fold (js : List (Fin k)) :
      (frameFold f i js).eval env = .cons (fun _ => centre + (js.map g).sum) .nil := by
    induction js with
    | nil =>
      change Tuple.cons ((CellRows.endpoint (.here : Slot [CVec width,Vec k] _) _).eval env) .nil = _
      simp only [List.map_nil,List.sum_nil,add_zero]
      exact congrArg (fun a : Tensor R0 => Tuple.cons a .nil) (funext (CellRows.endpoint_eval _ env _))
    | cons j js ih =>
      simp only [frameFold,pipeMaps_eval,pairMaps_eval,show (frameProduct (f i j.castSucc) j).eval env =
        .cons (fun _ => g j) .nil from frameProduct_eval w q _ _,ih,Tuple.append,addScalars_eval,
        List.map_cons,List.sum_cons,add_left_comm]
  change (frameFold f i (List.finRange k)).eval env = _
  rw [fold]
  simp only [← List.ofFn_id,List.map_ofFn,List.sum_ofFn,Function.comp_apply,id_eq,frameAt,centre,g]

private theorem inverseScalar_eval (u : Tensor R0) :
    inverseScalar.eval (.cons u .nil) = .cons (fun a => (u a)⁻¹) .nil := by
  change Tuple.cons (F := Tensor) (a := R0) (fun _ => ∑ a : Coord [], 1/u a) .nil = _
  congr 1
  funext o
  have same (a : Coord []) : a = o := by funext j; exact Fin.elim0 j
  simp_rw [same]
  simp [Coord,one_div]

theorem periodFrame_eval (s : ShiftEnclosure.Layout)
    (f : FrameLayout width s.chart.parameters n) (i : Fin n)
    (shape : Tensor (ShapeValues.Data s)) (w : Tensor (CVec width)) (q : Fin s.chart.parameters → ℝ) :
    (periodFrame s f i).eval (.cons shape (.cons w (.cons (fun u => q (u 0)) .nil))) =
      .cons (fun _ => ShapeValues.periodAt s shape q) (.cons (fun _ => frameAt f w q i) .nil) := by
  unfold periodFrame
  simp only [pipeMaps_eval,pairMaps_eval]
  let result := (ShapeValues.frequency s).eval (.cons shape (.cons (fun u => q (u 0)) .nil))
  change (inverseScalar.eval result).append
    ((affineFrame f i).eval (.cons w (.cons (fun u => q (u 0)) .nil))) = _
  rw [affineFrame_eval]
  have one : result = .cons (result.get .here) .nil := by
    cases result with | cons a tail => cases tail; rfl
  rw [one,inverseScalar_eval]
  congr 2

end
end AlpogeBuckmaster.Translation.WeightEnclosure
