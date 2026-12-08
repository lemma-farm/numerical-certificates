import Translation.AssemblyPotentialNativeMomentDensityColumns
import Translation.AssemblyPotentialNativeMomentLayout
import Certificate.AssemblyPotentialNativeLocal

namespace AlpogeBuckmaster.Translation.AssemblyPotential.ProfileProgram

open NumericalCertificates RealNode ComplexNode
open AssemblyRows AssemblyRows.NativeBand
open AssemblyCellBlocks.Packed CellCalculusRecord AssemblyGamma
open CellReductionCredit (ScalarMap constant)
open CellReductionPivot (Arithmetic binary)
noncomputable section

local infixl:65 " +ₘ " => binary Arithmetic.add
local infixl:70 " *ₘ " => binary Arithmetic.mul
local infixl:70 " /ₘ " => binary Arithmetic.div

variable {shift : RowShift.Layout n} {l : FiniteLayout P shift k} {p : CellPlan n}
    {a : p.Inputs P l.rowCount k}

/-- Polynomial operand maps compiled from the volume bases, model, leaf and
original coupling tables. -/
structure DensityOperands (l : FiniteLayout P shift k) where
  profileDegree : Fin n → ℕ
  couplingDegree : Fin n → ℕ
  localDegree : Fin n → ℕ
  profile : ∀ K, Bool → (shift.mesh.cells K).resolved → Fin 12 → Fin (l.rowCount K) →
    Column P (profileDegree K)
  coupling : ∀ K, (ℤ × ℤ) → Fin 12 → Fin 12 → Column P (couplingDegree K)
  localMatrix : ∀ K, (shift.mesh.cells K).resolved → Fin 12 → Fin 12 → Column P (localDegree K)

def DensityOperands.coreDegree (o : DensityOperands l) (K : Fin n) : ℕ :=
  o.profileDegree K + max (o.couplingDegree K) (o.localDegree K) + o.profileDegree K

private def radiusColumn (radial : Bool) : Column P 1 :=
  NativeTensor.tabulate fun o => rowRealMap
    (constant (if (o 0).val = (if radial then 1 else 0) ∧ (o 1).val = 0 then 1 else 0))

def DensityOperands.densityColumn (o : DensityOperands l) (b : LocalOperands P n) (K : Fin n)
    (term : NativeKeptTerm (shift.mesh.cells K).resolved (Fin (a.couplingCodes K).groups))
    (i j : Fin (l.rowCount K)) : Column P (o.coreDegree K + 1) :=
  let upper := o.profile K true
  let band := o.profile K false
  let q := b.header K
  let β := gradCostMap (P := P)
  let split := fun c g v (F : Fin 12 → Fin (l.rowCount K) → Column P (o.profileDegree K)) =>
    splitColumn c g v (fun r => F r i) (fun r => F r j)
  let core : Column P (o.coreDegree K) :=
    match term with
    | .upper ι ι' => padColumn
        (sesqColumn (fun r => upper ι r i) (o.coupling K (ι.val - ι'.val)) (fun r => upper ι' r j)) _
    | .mixed ι ι' => padColumn
        (sesqColumn (fun r => upper ι r i) (o.coupling K (ι.val - ι'.val)) (fun r => band ι' r j)) _
    | .localPart ι => padColumn
        (sesqColumn (fun r => band ι r i) (o.localMatrix K ι) (fun r => band ι r j)) _
    | .absorb ι =>
      let f := b.leaf K ι.val
      padColumn (split (f 2) (f 0) (f 1) (band ι)) _
    | .group g ι =>
      let f := b.group K g.val
      let d := f 4 /ₘ constant 2 *ₘ f 1
      padColumn (split (f 0) (d *ₘ q 0) (d /ₘ q 0) (upper ι)) _
    | .error ι => padColumn
        (split (constant 2 *ₘ q 2) (β *ₘ q 3 *ₘ (q 1 +ₘ q 0))
          (constant 2 *ₘ β *ₘ q 3 /ₘ q 1) (upper ι)) _
    | .long ι => padColumn
        (scaleColumn (rowRealMap (b.longFactorMap K ι.val))
          (split (constant 2 *ₘ q 9) (β *ₘ q 10 *ₘ (q 1 +ₘ q 0))
            (constant 2 *ₘ β *ₘ q 10 /ₘ q 1) (upper ι))) _
    | .high ι => padColumn
        (split (q 6 *ₘ q 4) (β *ₘ q 5 *ₘ q 7) (β *ₘ q 5 *ₘ q 8) (upper ι)) _
  mulColumns core (radiusColumn (match term with | .absorb _ => (shift.mesh.cells K).axis | _ => true))

end
end AlpogeBuckmaster.Translation.AssemblyPotential.ProfileProgram
