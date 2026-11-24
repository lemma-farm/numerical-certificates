import Translation.EnergyLeafFaceRows
import Translation.CellCalculusRecordCore
import NumericalCertificates.Auxiliary

namespace AlpogeBuckmaster.Translation.EnergyLeaf.FaceRows
open NumericalCertificates RealNode
open Breakdown.CellCert.CellAnalysis Breakdown.CellCert.CellFormula
open CellCalculusLayout (sideCount sideTag cornerCount cornerTag)
open private datum_eq from Translation.CellCalculusRecordCore
noncomputable section

abbrev TestSource (P : TensorTy) := Fin 4 → (d : ℕ) → TensorMap [P] [Vec (d+1)]

private def datumColumn {P : TensorTy} {modes : Finset ℤ} {Q q : ℕ} (axis : Bool)
    (walls : TensorMap [P] Walls) (tests : TestSource P)
    (datum : CellDatum modes Q q (sideCount axis) (sideCount axis) (cornerCount axis)) : Column P :=
  match datum with
  | .inr (.inr (.inl (_, s, a, d))) =>
      let e := sideTag axis s
      Column.velocityEntry P (fun f => decide (f = e)) a (SideTest.onFace walls e (tests e d.val))
  | .inr (.inr (.inr (.inl (_, s, a, d)))) =>
      let e := sideTag axis s
      Column.gradientEntry P (fun f => decide (f = e)) a (SideTest.onFace walls e (tests e d.val))
  | .inr (.inr (.inr (.inr (.inr (.inl (_, c, a)))))) =>
      let tag := cornerTag axis c
      Column.cornerEntry P tag.1 tag.2 a
  | _ => Column.empty P

/-- Compile the column selection from static mesh and datum indices. -/
def nativeColumn {P : TensorTy} (s : RowShift.Layout n) (K : Fin n) (label : ℤ × ℤ)
    (walls : TensorMap [P] Walls) (tests : TestSource P)
    (x : (CellCalculusLayout.layout s (fun _ => 0) K label).Datum) : Column P :=
  datumColumn (s.mesh.cells K).axis walls tests x

end
end AlpogeBuckmaster.Translation.EnergyLeaf.FaceRows
