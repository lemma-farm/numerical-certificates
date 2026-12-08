import Certificate.AssemblyRowFunctionalNativeRowMap
import Translation.TreeCandidateProgramTools
import Auxiliary.TreeGaugeKernel

namespace AlpogeBuckmaster.Translation.AssemblyRows.RowMapProgram
open NumericalCertificates RealNode ComplexNode TreeCandidate.Program
open TreeGauge (EntriesVanish productValue)
open private gateC gateC_eq from Auxiliary.TreeGaugeKernel
noncomputable section

private theorem difference_eq (a b : Tensor (CMat r c)) (o : Coord [r,c]) :
    ((difference r c).eval (.cons a (.cons b .nil))).get .here o = a o - b o := by
  let i : Fin r := o 0
  let j : Fin c := o 1
  change (∑ u : Coord [r,c], ∑ v : Coord [r,c],
    (a u - b v) * gateC i (u 0) * gateC j (u 1) * gateC i (v 0) * gateC j (v 1)) = _
  simp_rw [sumMatrix]
  change (∑ x : Fin r, ∑ y : Fin c, ∑ u : Fin r, ∑ v : Fin c,
    (a (pairCoord x y) - b (pairCoord u v)) * gateC i x * gateC j y * gateC i u * gateC j v) = _
  have eta : pairCoord i j = o := by
    funext z
    exact Fin.cases rfl (fun z => Fin.cases rfl (fun z => z.elim0) z) z
  simp [gateC_eq, mul_ite, eta]

theorem onRange_eval (raw exactRow : Values P (CMat r c)) (range : Values P (CMat c t)) (w : Tensor P) :
    read (onRange raw exactRow range) w =
      productValue (fun o => read raw w o - read exactRow w o) (read range w) := by
  rw [onRange, read_pairKernel, read_pairKernel]
  have eq : ((difference r c).eval (.cons (read raw w) (.cons (read exactRow w) .nil))).get .here =
      (fun o => read raw w o - read exactRow w o) := funext (difference_eq _ _)
  rw [eq]
  rfl

theorem check_sound (raw exactRow : Values P (CMat r c)) (range : Values P (CMat c t)) (w : Tensor P)
    (h : ∀ ε > 0, (check raw exactRow range).Mem w (tests (fun _ : Fin 0 => 0) ε)) :
    EntriesVanish (productValue (fun o => read raw w o - read exactRow w o) (read range w)) := by
  rw [← onRange_eval]
  intro ε he o
  have hn := h ε he
  rw [check, kernel_mem, TensorMap.pairMaps_eval, static_eval, readTuple, slack_eval] at hn
  have ok : allPositive [[r,t]] ((TreeGauge.zeroEntries r t).eval
      (.cons (read (onRange raw exactRow range) w) (.cons (fun _ => ε) .nil))) := hn
  exact ok.1 o

end
end AlpogeBuckmaster.Translation.AssemblyRows.RowMapProgram
