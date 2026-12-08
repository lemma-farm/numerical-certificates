import Certificate.AdjointDefectRowBudgets

namespace AlpogeBuckmaster.Translation.AdjointDefectEnclosure

open NumericalCertificates RealNode

private def scalarInputs (P : TensorTy) (k : ℕ) : TensorMap (P :: Tests k) [P,R0] :=
  tensorMap [w,ε,_q,_σ,_y] => yieldTensors [w,ε]

def budgetOnRadialQuery (b : BudgetLayout P k) (j : Fin k) : Region P (Tests k) :=
  let r := rowBudgets b j
  ⟨r.shapes, (scalarInputs P k).pipeMaps r.residuals⟩

def energyBundleChecks (layouts : List (EnergyLayout P m k)) (b : BudgetLayout P k) (j : Fin k) :
    List (Region P (Tests k)) :=
  budgetOnRadialQuery b j :: layouts.map fun s => (energyCertificate s).conclusion

/-- A single row certificate supplies every requested radial profile and
the scalar budgets, all at the same candidate and positive slack. -/
def energyBundle (layouts : List (EnergyLayout P m k)) (b : BudgetLayout P k) (j : Fin k) :
    Certificate P (Tests k) where
  premise := ⟨[[]], tensorMap [_w,ε,_q,_σ,_y] => yieldTensors [ε]⟩
  conclusion := (energyBundleChecks layouts b j).foldr Region.inter
    ⟨[], tensorMap [_w,_ε,_q,_σ,_y] => yieldTensors []⟩

end AlpogeBuckmaster.Translation.AdjointDefectEnclosure
