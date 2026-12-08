import Translation.CellCalculusRecordCore

namespace AlpogeBuckmaster.Translation.CellCalculusRecord
open NumericalCertificates RealNode ComplexNode
noncomputable section

variable {P : TensorTy} {s : RowShift.Layout n} {k : ℕ}

/-- The selected relation matrix and its candidate inverse occupy two finite
views of the same parent tensor. -/
structure ParameterSlices (l : Layout P s k) where
  values : ∀ K (ι : (s.mesh.cells K).resolved),
    TensorMap [P] [CMat (l.params.rows K ι) (l.params.rows K ι),
      CMat (l.params.rows K ι) (l.params.rows K ι)]

/-- The first matrix is linked to the paper's actual selected relation block. -/
structure ParameterChecks (l : Layout P s k) (v : ParameterSlices l) (w : Tensor P) : Prop where
  block_eq : ∀ K ι, ((v.values K ι).eval (.cons w .nil)).get .here =
    CellParam.Selection.blockTensor ((l.plan w).selection K ι)
  pass : ∀ K ι, (CellParam.certificate (l.params.rows K ι)
    (decide ((l.plan w).selection K ι).Valid) (v.values K ι)).conclusion.Mem w .nil

private theorem pair_parts (x : Tuple Tensor [A,B]) :
    x = .cons (x.get .here) (.cons (x.get (.next .here)) .nil) := by
  cases x with
  | cons a r =>
    cases r with
    | cons b t => cases t; rfl

def ParameterChecks.replay (l : Layout P s k) (v : ParameterSlices l) (w : Tensor P)
    (h : ParameterChecks l v w) :
    CellCalculusLayout.ParamReplay s (l.rowData w) (l.plan w) w where
  inv K ι := ((v.values K ι).eval (.cons w .nil)).get (.next .here)
  check K ι := by
    let d := CellParam.certificate (l.params.rows K ι)
      (decide ((l.plan w).selection K ι).Valid) (v.values K ι)
    refine ⟨[],d.premise,v.values K ι,fun _ => .nil,?_ ,?_ ,?_⟩
    · intro _
      trivial
    · intro _
      unfold CellParam.inverseArgs
      rw [← h.block_eq K ι]
      exact pair_parts _
    · intro q _
      cases q
      exact h.pass K ι

end
end AlpogeBuckmaster.Translation.CellCalculusRecord
