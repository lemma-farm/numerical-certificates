import NumericalCertificates.Auxiliary.Fixed
import NumericalCertificates.Auxiliary.Families
import bridge.Mesh
import bridge.Denominators
import bridge.CoverView
import bridge.PathView
import bridge.QueryView
import bridge.EndView
import bridge.TimeSteps
import bridge.SignView

/-!
# A numerical certificate for Euler nonuniqueness

For every circulation `G` in the prescribed interval, the sector-three Evans
function must wind once on each of two contours. The count contour is a fixed
rectangle. The gap contour has prescribed left edge and may vary between
circulation cells.

A single integer tensor supplies rational bounds for the entire argument.
The quantifier in `(certificate layout).Valid` chooses that tensor once.
The bounds must then hold for **every** admissible test point, including
points between subdivision vertices.

## What one Taylor step certifies

In logarithmic radius `s`, the Evans solution satisfies

    ψ″ = Q ψ,      Q = 9 + 3i ϖ′ / (λ + 3i Ω_G).

For every spectral parameter `λ` on the segment and every `G` in the cell,
a step carries bounds for both `ψ` and `ψ′` from its left endpoint to its
right endpoint. The coefficient recurrences, a Grönwall bound on the whole
step, and an order-16 Taylor remainder justify that inclusion. Consecutive
steps share the very same endpoint entry in the witness. Time is a tensor
axis. One universally quantified integer selects the step whose two endpoints
are tested.
-/

noncomputable section

namespace EulerCertificate

open NumericalCertificates.Auxiliary

open NonUniqueEuler.Verify NonUniqueEuler.Verify.Contract NumericalCertificates

/-- Finite shapes and contour incidences for the two circulation covers. -/
abbrev Layout := NonUniqueEuler.Verify.Contract.EulerLayout

abbrev Conditions (layout : Layout) := List (Obligation (Master layout.storage))

/-- Enclose the Evans function on a segment (or a single junction point) and
certify its specified strict sign. The end-region estimates connect the
Taylor grid to the initial data and to the final Evans value. -/
def evansObligations (layout : Layout) (query : SpectralQuery layout.storage) :
    Conditions layout :=
  [Query.obligation query, Contour.signObligation query] ++
  Ends.obligations query.id ++
  trajectoryObligations (l := layout) query.cell query.id 3

/-- Traverse the four edges of the rectangle. Each segment has an open
half-plane containing all its Evans values. Where the slit-plane label
changes, the imaginary sign fixes the crossing's contribution to winding. -/
def cellObligations (layout : Layout) (run : RunLayout layout.storage) (cell : Fin run.size) :
    Conditions layout :=
  [Path.obligation run cell, Contour.windingObligation run cell] ++
  forEachIndex (run.segments cell) (fun i => evansObligations layout (run.segment cell i)) ++
  forEach (run.path cell).junctions (fun i => evansObligations layout (run.junction cell i))

/-- The circulation cells cover the prescribed interval without gaps. -/
def runObligations (layout : Layout) (item : Item) (run : RunLayout layout.storage) :
    Conditions layout :=
  Cover.obligation run item :: forEachIndex run.size (cellObligations layout run)

/-- The integer encoding gives every rational coordinate a positive denominator. -/
def rationalEncoding (layout : Layout) : Obligation (Master layout.storage) :=
  ⟨_, [], denominatorCertificate layout.storage, .ret (.cons .here .nil)⟩

def obligations (layout : Layout) : Conditions layout :=
  rationalEncoding layout ::
    (runObligations layout .count layout.count ++ runObligations layout .gap layout.gap)

/-- Probe bank for the Euler certificate. The convolution of
two coefficient rows needs at most `2*n` complex probes. The remaining slots
serve scalar geometry, end-region estimates, and the vector of Taylor terms. -/
def taylorProbes (n : Nat) : List TensorTy :=
  let integer : TensorTy := ⟨.int, []⟩
  let real : TensorTy := ⟨.real, []⟩
  let complex : TensorTy := ⟨.complex, []⟩
  [integer, real, real, real] ++ List.replicate (2*n) complex ++
    [real, complex, complex, complex, ⟨.real, [n+1]⟩, real]

/-- One witness must satisfy both contour families. The probe signature
depends only on Taylor order, so reading this type requires no traversal of
the grid, the contours, or the witness. -/
@[irreducible] def certificate (layout : Layout) :
    NumericalCertificates.Certificate (Master layout.storage) (taylorProbes 16) :=
  fixedContract (taylorProbes 16) (obligations layout)

/-- A layout belongs to this set if one tensor satisfies all its universal inclusions. -/
def validLayouts : Set Layout := {layout | (certificate layout).Valid}

end EulerCertificate
