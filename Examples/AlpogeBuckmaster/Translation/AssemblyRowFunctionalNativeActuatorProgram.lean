import Certificate.AssemblyRowFunctionalNativeActuatorProgram
import Translation.CellLeafQuery
import Auxiliary.FarFieldValues
import Translation.FourierReferenceSecantMap
import Translation.InstanceDataModelEvalPoly
import Translation.InstanceDataModelEvalPoint
import Translation.WeightEnclosureNorms
import Translation.CellPolynomials

namespace AlpogeBuckmaster.Translation.AssemblyRows.NativeProgram
open NumericalCertificates RealNode ComplexNode Breakdown Breakdown.CertCell Breakdown.CellCert.CellAnalysis
open CellPolynomials TensorMap InstanceModel
open ComplexNode.CoordinateEvaluation (sum_scalar)
open private cis cis_eq from Translation.ProfileAngle
noncomputable section

def read (m : TensorMap [P] [Q]) (w : Tensor P) : Tensor Q :=
  (m.eval (.cons w .nil)).get .here

theorem read_eval (m : TensorMap [P] [Q]) (w : Tensor P) :
    m.eval (.cons w .nil) = .cons (read m w) .nil := by
  unfold read
  generalize m.eval (.cons w .nil) = t
  cases t with | cons a rest => cases rest; rfl

def scalar (m : TensorMap [P] [R0]) (w : Tensor P) : ℝ := read m w (fun j => j.elim0)

theorem scalar_eval (m : TensorMap [P] [R0]) (w : Tensor P) :
    m.eval (.cons w .nil) = .cons (fun _ => scalar m w) .nil := by
  rw [read_eval]
  apply congrArg (fun a : Tensor R0 => Tuple.cons a .nil)
  funext o
  exact congrArg (read m w) (funext fun j => j.elim0)

def inputs (u v σ θ ε : ℝ) : Tuple Tensor Tests :=
  .cons (fun _ => u) (.cons (fun _ => v) (.cons (fun _ => σ) (.cons (fun _ => θ) (.cons (fun _ => ε) .nil))))

private theorem fold_mem (w : Tensor P) (x : Tuple Tensor Tests) (rows : List (Region P Tests))
    (h : (rows.foldr Region.inter ⟨[],.ret .nil⟩).Mem w x) (r : Region P Tests) (hr : r ∈ rows) :
    r.Mem w x := by
  induction rows with
  | nil => simp at hr
  | cons head tail ih =>
    obtain ⟨h₁,h₂⟩ := (Region.inter_mem _ _ _ _).mp h
    rcases List.mem_cons.mp hr with eq | ht
    · exact eq.symm ▸ h₁
    · exact ih h₂ ht

theorem project (rows : List (Region P Tests)) (w : (certificate rows).witness)
    (r : Region P Tests) (hr : r ∈ rows) (u v σ θ ε : ℝ) (he : 0 < ε) :
    r.Mem w.val (inputs u v σ θ ε) := by
  have premise : (certificate rows).premise.Mem w.val (inputs u v σ θ ε) := by
    change (∀ _ : Coord [], 0 < ε) ∧ True
    exact ⟨fun _ => he,trivial⟩
  exact fold_mem w.val _ rows (w.property _ premise) r hr

theorem point_eval (walls : TensorMap [P] [Vec 4]) (w : Tensor P) (u v σ θ ε : ℝ) :
    let p := CellLeafQuery.point (CellLeafQuery.decodeBox walls w) u v
    (point walls).eval (.cons w (inputs u v σ θ ε)) = .cons (fun _ => p.1) (.cons (fun _ => p.2) .nil) := by
  intro p
  simp only [point, pipeMaps_eval]
  let keep : TensorMap [R0,R0,R0] [R0,R0] := .ret (.cons .here (.cons (.next .here) .nil))
  change keep.eval ((CellLeafQuery.query walls).eval (.cons w (CellLeafQuery.seeds u v))) = _
  rw [CellLeafQuery.query_eval]
  rfl

private theorem endpoint_eval (v : Tensor (Vec 4)) (j : Fin 4) :
    (PairSurrogate.Native.vectorEntry 4 j).eval (.cons v .nil) = .cons (fun _ => v (vecCoord j)) .nil := by
  apply congrArg (fun a : Tensor R0 => Tuple.cons a .nil)
  funext o
  change (∑ i : Coord [4], ((if (i 0).val - (j.val : ℤ) = 0 then 1 else 0 : ℤ) : ℝ) * v i) = _
  exact sum_delta_vector_fin v j

theorem geometry_eval (walls : TensorMap [P] [Vec 4]) (w : Tensor P) (u v σ θ ε : ℝ) :
    let B := CellLeafQuery.decodeBox walls w
    let p := CellLeafQuery.point B u v
    (geometry walls).eval (.cons w (inputs u v σ θ ε)) =
      .cons (fun _ => B.r₁) (.cons (fun _ => B.r₂) (.cons (fun _ => B.z₁)
        (.cons (fun _ => B.z₂) (.cons (fun _ => p.1) (.cons (fun _ => p.2) .nil))))) := by
  intro B p
  simp only [geometry, pairMaps_eval, pipeMaps_eval, point_eval]
  rw [show (base P).eval (.cons w (inputs u v σ θ ε)) = .cons w .nil from rfl, read_eval walls]
  simp only [endpoints,pairMaps_eval, endpoint_eval]
  rfl

theorem phases_eval (w : Tensor P) (u v σ θ ε : ℝ) :
    (phases P).eval (.cons w (inputs u v σ θ ε)) =
      .cons (fun _ => Complex.exp ((θ : ℂ) * Complex.I)) (.cons (fun _ => σ) .nil) := by
  change (Tuple.cons (F := Tensor) (a := C0) (fun _ => ∑ _ : Coord [], cis θ)
    (.cons (a := R0) (fun _ => σ) .nil)) = _
  simp only [sum_scalar, cis_eq]

theorem modelSample_at (s : Layout n) (data : TensorMap [P] [Data s]) (walls : TensorMap [P] [Vec 4])
    (K : Fin n) (f : Field) (ι : Label) (w : Tensor P) (u v σ θ ε : ℝ) (j : Fin f.components) :
    let B := CellLeafQuery.decodeBox walls w
    let p := CellLeafQuery.point B u v
    ((modelSample s data walls K f ι).eval (.cons w (inputs u v σ θ ε))).get .here (vecCoord j) =
      (polynomial s (read data w) K f ι j.val).eval B p := by
  intro B p
  simp only [modelSample, modelArgs, pipeMaps_eval, pairMaps_eval, geometry_eval, phases_eval]
  rw [show (base P).eval (.cons w (inputs u v σ θ ε)) = .cons w .nil from rfl, read_eval data]
  exact localPoly_eval s K f ι (read data w) B p.1 p.2 1 (Complex.exp ((θ : ℂ)*Complex.I)) σ j

private theorem position_eval (p : ℝ × ℝ) :
    PairSurrogate.Native.position.eval (.cons (fun _ => p.1) (.cons (fun _ => p.2) .nil)) =
      .cons (fun _ => 0) (.cons (ShiftEnclosure.vectorTensor (planePoint p)) .nil) := by
  simp only [PairSurrogate.Native.position, pairMaps_eval, pipeMaps_eval]
  change (Tuple.cons (F := Tensor) (a := R0) (fun _ => 0) .nil).append
    ((FarField.planePointMap R0).eval (FarField.planeInput (fun _ => 0) p)) = _
  rw [FarField.planePointMap_eval]
  rfl

theorem exactArgs_eval (field : TensorMap [P] [Q]) (walls : TensorMap [P] [Vec 4])
    (w : Tensor P) (u v σ θ ε : ℝ) :
    let p := CellLeafQuery.point (CellLeafQuery.decodeBox walls w) u v
    (exactArgs field walls).eval (.cons w (inputs u v σ θ ε)) =
      FourierReference.velocityInputs (read field w) 0 (planePoint p) := by
  intro p
  simp only [exactArgs, pairMaps_eval, pipeMaps_eval, point_eval, position_eval]
  rw [show (base P).eval (.cons w (inputs u v σ θ ε)) = .cons w .nil from rfl, read_eval field]
  rfl

theorem envelopeValue_at (walls : TensorMap [P] [Vec 4]) (coef : TensorMap [P] [CMat (d+1) (d+1)])
    (w : Tensor P) (u v σ θ ε : ℝ) (o : Coord []) :
    let B := CellLeafQuery.decodeBox walls w
    let p := CellLeafQuery.point B u v
    ((envelopeValue walls coef).eval (.cons w (inputs u v σ θ ε))).get .here o =
      (decodeCellPoly d (read coef w)).eval B p := by
  intro B p
  simp only [envelopeValue, pipeMaps_eval, pairMaps_eval, geometry_eval]
  rw [show (base P).eval (.cons w (inputs u v σ θ ε)) = .cons w .nil from rfl, read_eval coef]
  exact evaluate_cellPoly d (read coef w) B p o

end
end AlpogeBuckmaster.Translation.AssemblyRows.NativeProgram
