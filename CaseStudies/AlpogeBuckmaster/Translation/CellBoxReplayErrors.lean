import Certificate.CellBoxReplayErrors
import Translation.InstanceDataModel

namespace AlpogeBuckmaster.Translation.CellBoxReplay

open NumericalCertificates RealNode Breakdown.CertCell

noncomputable section

def errorVector (e : ModelErrors) : Tensor (Vec 5) :=
  fun o => ![e.velocity,e.vorticity,e.strain,e.vorticityGrad,e.periodInverse] (o 0)

theorem errorValues_eval (s : InstanceModel.Layout n) (w : Tensor (InstanceModel.Data s)) (K : Fin n) :
    (errorValues s K).eval (.cons w .nil) =
      .cons (errorVector (InstanceModel.errors s w K)) .nil := by
  let env : Tuple Tensor [InstanceModel.Data s] := .cons w .nil
  let read (j : Fin 9) := (CellRows.endpoint (.here : Slot [InstanceModel.Data s] _)
    (1 + 9*K.val + j.val)).eval env
  have read_eq (j : Fin 9) (u : Coord []) : read j u = InstanceModel.errorValue s w K j := by
    exact CellRows.endpoint_eval _ _ (InstanceModel.errorAddress s K j) _
  let gate (i : ℤ) (j : ℤ) : ℝ := ((if i-j=0 then 1 else 0 : ℤ) : ℝ)
  change Tuple.cons (F := Tensor) (a := Vec 5) (fun o : Coord [5] =>
    ∑ a : Coord [], ∑ b : Coord [], ∑ c : Coord [], ∑ d : Coord [], ∑ t : Coord [],
      (gate (o 0).val 0 * read 0 a + gate (o 0).val 1 * read 1 b +
      gate (o 0).val 2 * read 2 c + gate (o 0).val 3 * read 3 d +
      gate (o 0).val 4 * read 8 t)) .nil = _
  congr 1
  funext o
  simp only [read_eq, errorVector]
  generalize o 0 = i
  fin_cases i <;> norm_num [InstanceModel.errors, gate, Coord]

end
end AlpogeBuckmaster.Translation.CellBoxReplay
