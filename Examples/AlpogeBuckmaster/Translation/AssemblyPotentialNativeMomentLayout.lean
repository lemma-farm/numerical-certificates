import Translation.AssemblyCellCouplingStatic
import Translation.AssemblyPotentialNativeNormal

namespace AlpogeBuckmaster.Translation.AssemblyPotential

open NumericalCertificates RealNode ComplexNode CellCalculusRecord
open AssemblyCellBlocks.Packed AssemblyGamma
noncomputable section

/-- The term addresses depend only on the static mode and group dictionaries. -/
inductive NativeKeptTerm (Mode Group : Type)
  | upper (a b : Mode)
  | mixed (a b : Mode)
  | localPart (a : Mode)
  | absorb (a : Mode)
  | group (g : Group) (a : Mode)
  | error (a : Mode)
  | long (a : Mode)
  | high (a : Mode)

def nativeTailDegree (shift : RowShift.Layout n) (K : Fin n) (ι : ℤ × ℤ)
    (j : Fin 12) : ℕ :=
  let d := ((shift.mesh.cells K).degree ι).2
  if j.val < 9 then d else d - 1

/-- Auxiliary polynomial tensors share the original candidate and its cell rows. -/
structure PotentialMomentLayout {shift : RowShift.Layout n}
    (l : FiniteLayout P shift k) {p : CellPlan n} (a : p.Inputs P l.rowCount k) where
  keptDegree : Fin n → ℕ
  portDegree : Fin n → ℕ
  kept : ∀ K, NativeKeptTerm (shift.mesh.cells K).resolved (Fin (a.couplingCodes K).groups) →
    TensorMap [P] [PolyColumns (l.rowCount K) (l.rowCount K) (keptDegree K)]
  port : ∀ K, (shift.mesh.cells K).resolved → Fin 12 →
    TensorMap [P] [PortColumns (l.rowCount K) (portDegree K)]
  projection : ∀ K (ι : (shift.mesh.cells K).resolved) (j : Fin 12),
    TensorMap [P] [PortColumns (l.rowCount K) (nativeTailDegree shift K ι.val j)]

end
end AlpogeBuckmaster.Translation.AssemblyPotential
