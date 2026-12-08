import Translation.AssemblyPotentialNativeMomentLayout
import Translation.AssemblyPotentialNativeMoments
import Translation.AssemblyGammaNativeProjection

namespace AlpogeBuckmaster.Translation.AssemblyPotential

open NumericalCertificates Breakdown.CertCell CellCalculus Assembly
open AssemblyCellBlocks.Packed CellCalculusRecord AssemblyGamma
noncomputable section
set_option maxRecDepth 2200
set_option maxHeartbeats 900000

variable {shift : RowShift.Layout n} (l : FiniteLayout P shift k) {p : CellPlan n}
    (a : p.Inputs P l.rowCount k) (w : Tensor P) (D : CellLayerData k U e m)
    (same : l.toLayout.mesh w = D.mesh)

local notation "D₀" => l.withCharges w D same
local notation "R₀" => l.decodeWithPins w D same
local notation "A₀" => p.axes l w D same
local notation "Q₀" => AssemblyCouplingPacked.decode (a.couplingLayout l w D same) w
local notation "idx" K => Fin.cast (Eq.symm (congrArg CellMesh.count same)) K

private def staticMode (K : Fin D.mesh.count) (ι : D.mesh.resolved K) :
    (shift.mesh.cells (idx K)).resolved :=
  ⟨ι.val, Eq.mp (congrArg (ι.val ∈ ·) (resolved_at_native l w D same K)) ι.property⟩

private def staticTerm (K : Fin D.mesh.count) (t : KeptTerm Q₀ K) :
    NativeKeptTerm (shift.mesh.cells (idx K)).resolved (Fin (a.couplingCodes (idx K)).groups) :=
  let mode := staticMode l w D same K
  match t with
  | .upper i j => .upper (mode i) (mode j)
  | .mixed i j => .mixed (mode i) (mode j)
  | .localPart i => .localPart (mode i)
  | .absorb i => .absorb (mode i)
  | .group g i => .group g (mode i)
  | .error i => .error (mode i)
  | .long i => .long (mode i)
  | .high i => .high (mode i)

theorem nativeTailDegree_eq (K : Fin D.mesh.count) (ι : D.mesh.resolved K) (j : Fin 12) :
    tailDegree (R := R₀) K ι j = nativeTailDegree shift (idx K) ι.val j := by
  unfold tailDegree nativeTailDegree
  rw [projectionDegree_eq l w D same K ι.val]

variable {l a}

/-- Interpret the fixed coefficients in the exact ordering of the native assembly. -/
def PotentialMomentLayout.views (m : PotentialMomentLayout l a) : MomentViews P A₀ Q₀ where
  keptDegree K := m.keptDegree (idx K)
  portDegree K := m.portDegree (idx K)
  kept K t := m.kept (idx K) (staticTerm l a w D same K t)
  port K ι j := m.port (idx K) (staticMode l w D same K ι) j
  projection K ι j := (nativeTailDegree_eq l w D same K ι j).symm ▸
    m.projection (idx K) (staticMode l w D same K ι) j

end
end AlpogeBuckmaster.Translation.AssemblyPotential
