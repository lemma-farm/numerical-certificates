import Certificate.PotentialLayout
import Certificate.PotentialSeries
import Certificate.PotentialCyl

namespace AlpogeBuckmaster.Translation.PotentialEntry

open NumericalCertificates ProfileField

/-- Potential and pin tables read the same candidate. All cylindrical pins
use the same two radii. -/
structure Tables (P : TensorTy) (n k : ℕ) where
  seriesChart : Fin k → ChartLayout P
  series : Fin k → PotentialSeries.Layout P
  meshRadius : TensorMap [P] [R0]
  supportRadius : TensorMap [P] [R0]
  cylindricalLabels : Fin k → List CellMesh.Key
  cylindricalAmp : Fin k → CellMesh.Key → Fin 3 → PotentialCyl.SplineLayout P
  pinCells : Fin k → PinCellLayout P n
  generator : Fin k → GeneratorLayout P

structure Layout (P : TensorTy) (n k : ℕ) extends Tables P n k where
  active : Finset (Fin k)
  mesh : CellMesh.Layout n
  walls : TensorMap [P] [CellMesh.Data n]

def cylindrical (s : Layout P n k) (i : Fin k) : PotentialCyl.Layout P where
  meshRadius := s.meshRadius
  support := s.supportRadius
  labels := s.cylindricalLabels i
  amp := s.cylindricalAmp i

def chartCertificate (c : ChartLayout P) := ProfileField.certificate c.chart []

def generatorCertificate (g : GeneratorLayout P) := compactField g.chart g.members g.edge

def meshCheck (s : Layout P n k) : Region P [R0] :=
  onView s.walls (CellMesh.certificate s.mesh).conclusion

def seriesCheck (s : Layout P n k) (i : Fin k) : Region P [R0] :=
  let c := s.seriesChart i
  (onView c.data (chartCertificate c).conclusion).inter (PotentialSeries.certificate (s.series i)).conclusion

def pinCheck (s : Layout P n k) (i : Fin k) : Region P [R0] :=
  let g := s.generator i
  (PotentialCyl.certificate (cylindrical s i)).conclusion.inter
    (onView g.data (generatorCertificate g).conclusion)

def checks (s : Layout P n k) : List (Region P [R0]) :=
  [meshCheck s] ++ ((List.finRange k).filter fun i => i ∈ s.active).map (seriesCheck s) ++
    (List.finRange k).map (pinCheck s)

def certificate (s : Layout P n k) : Certificate P [R0] where
  premise := positiveSlack P
  conclusion := (checks s).foldr Region.inter ⟨[], tensorMap [_w, _ε] => yieldTensors []⟩

end AlpogeBuckmaster.Translation.PotentialEntry
