import Certificate.CellMesh
import Certificate.CompactField

namespace AlpogeBuckmaster.Translation.PotentialEntry

open NumericalCertificates ProfileField

structure ChartLayout (P : TensorTy) where
  chart : Chart
  data : TensorMap [P] [ProfileField.Data chart []]

structure GeneratorLayout (P : TensorTy) where
  chart : Chart
  members : List CompactMember
  edge : Fin (ProfileField.Data chart (members.map CompactMember.rep)).shape.head!
  data : TensorMap [P] [ProfileField.Data chart (members.map CompactMember.rep)]

structure PolynomialLayout (P : TensorTy) where
  degree : ℕ
  data : TensorMap [P] [⟨.complex, [degree+1, degree+1]⟩]

/-- The reflected branch may read coefficients at a label outside the sum. -/
structure PinCellLayout (P : TensorTy) (n : ℕ) where
  labels : Fin n → Finset CellMesh.Key
  coefficientLabels : Fin n → Finset CellMesh.Key
  polynomial : (i : Fin n) → {l // l ∈ coefficientLabels i} → Fin 3 → Fin 3 → PolynomialLayout P

private def slackMap (P : TensorTy) : TensorMap [P, R0] [R0] :=
  .ret (.cons (.next .here) .nil)

def positiveSlack (P : TensorTy) : Region P [R0] := ⟨[[]], slackMap P⟩

/-- Use the selected coefficients and the same slack as the parent test. -/
def onView (view : TensorMap [P] [Q]) (r : Region Q [R0]) : Region P [R0] :=
  let parent : TensorMap [P, R0] [P] := .ret (.cons .here .nil)
  let args := (parent.pipeMaps view).pairMaps (slackMap P)
  ⟨r.shapes, args.pipeMaps r.residuals⟩

end AlpogeBuckmaster.Translation.PotentialEntry
