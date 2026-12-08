import Translation.CellReduction
import Translation.CellCalculusRecordParamCertificate

namespace AlpogeBuckmaster.Translation.CellReduction
open NumericalCertificates
open InstanceData.Reduction (Layout parameters rowLayout)
open CellCalculusRecord (ParameterSlices ParameterChecks)
noncomputable section

variable {n width c e m extra : ℕ} {s : Layout n width c e m}
variable {cells : Programs (Data s extra) n (parameters s)}
variable {l : CellCalculusRecord.Layout (Data s extra) (rowLayout s).rowShift (parameters s)}

def withParameters (s : Layout n width c e m) (extra : ℕ)
    (cells : Programs (Data s extra) n (parameters s))
    {l : CellCalculusRecord.Layout (Data s extra) (rowLayout s).rowShift (parameters s)}
    (v : ParameterSlices l) : Certificate (Data s extra) (JointTests (Tests s) []) :=
  let view := identityView (Data s extra)
  join view view (certificate s extra cells) v.certificate

def originalWitness (v : ParameterSlices l) (w : (withParameters s extra cells v).witness) :
    (certificate s extra cells).witness := firstWitness _ _ _ _ w

def parameterWitness (v : ParameterSlices l) (w : (withParameters s extra cells v).witness) :
    v.certificate.witness := lastWitness _ _ _ _ w

theorem parameters_of_witness (v : ParameterSlices l) (w : (withParameters s extra cells v).witness)
    (linked : ∀ K ι, ((v.values K ι).eval (.cons w.val .nil)).get .here =
      CellParam.Selection.blockTensor ((l.plan w.val).selection K ι)) :
    ParameterChecks l v w.val :=
  v.checked_of_pass w.val ((parameterWitness v w).property .nil trivial) linked

end
end AlpogeBuckmaster.Translation.CellReduction
