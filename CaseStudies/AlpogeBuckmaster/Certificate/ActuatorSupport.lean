import Certificate.CellCover
import Certificate.FieldRadius

namespace AlpogeBuckmaster.Translation.ActuatorSupport
open NumericalCertificates ProfileField

/-- All views are programs on one parent tensor. The cell cover and every
physical radius check read the same scalar program. -/
structure Layout (P : TensorTy) (n k : ℕ) where
  mesh : CellMesh.Layout n
  walls : TensorMap [P] [CellMesh.Data n]
  radius : TensorMap [P] [R0]
  chart : Fin k → Chart
  members : Fin k → List CompactMember
  edge : (i : Fin k) → Fin (Data (chart i) ((members i).map CompactMember.rep)).shape.head!
  field : (i : Fin k) → TensorMap [P] [Data (chart i) ((members i).map CompactMember.rep)]

abbrev Tests := [R0,R0,R0]

private def witnessArg (P : TensorTy) : TensorMap (P :: Tests) [P] :=
  tensorMap [w,_ε,_r,_z] => yieldTensors [w]

private def slack (P : TensorTy) : TensorMap (P :: Tests) [R0] :=
  tensorMap [_w,ε,_r,_z] => yieldTensors [ε]

private def point (P : TensorTy) : TensorMap (P :: Tests) [R0,R0] :=
  tensorMap [_w,_ε,r,z] => yieldTensors [r,z]

def pull (args : TensorMap (P :: Tests) (Q :: T)) (condition : Region Q T) : Region P Tests :=
  ⟨condition.shapes, args.pipeMaps condition.residuals⟩

def radiusArgs (s : Layout P n k) : TensorMap (P :: Tests) [R0,R0] :=
  (slack P).pairMaps ((witnessArg P).pipeMaps s.radius)

def fieldCheck (s : Layout P n k) (i : Fin k) : Region P Tests :=
  let field := (witnessArg P).pipeMaps (s.field i)
  let compact := compactField (s.chart i) (s.members i) (s.edge i)
  (pull (field.pairMaps (slack P)) compact.conclusion).inter
    (pull (field.pairMaps (radiusArgs s)) (radiusCheck (s.chart i) (s.members i) (s.edge i)))

def coverCheck (s : Layout P n k) : Region P Tests :=
  let walls := (witnessArg P).pipeMaps s.walls
  pull (walls.pairMaps ((radiusArgs s).pairMaps (point P))) (CellCover.checks n)

def certificate (s : Layout P n k) : Certificate P Tests where
  premise := ⟨[[]],slack P⟩
  conclusion := (List.finRange k).foldr (fun i rest => (fieldCheck s i).inter rest) (coverCheck s)

end AlpogeBuckmaster.Translation.ActuatorSupport
