import Certificate.AssemblyEntryChecksNative

namespace AlpogeBuckmaster.Translation.AssemblyEntryChecksNative

open NumericalCertificates RealNode ComplexNode TreeCandidate.Program

/-- Table sizes fixed by the assembly axes, mode sets and signed tree. -/
structure CellShape where
  rows : ℕ
  columns : ℕ
  tests : ℕ
  tested : ℕ
  resolved : ℕ
  rank : ℕ
  gauges : ℕ
  pressure : ℕ
  modes : ℕ
  degree : ℕ

/-- Maps for the finite checks, all evaluated on a single parent tensor. -/
structure CellMaps (P : TensorTy) (s : CellShape) where
  owners : Values P (Flags s.rows)
  expected : Values P (Flags s.tests)
  leak : Values P (Vec s.tested)
  strain : Values P (Vec s.resolved)
  velocity : Values P (Vec s.resolved)
  kappa : Values P (Vec 2)
  remainder : Values P (CMat s.rows s.rows)
  weights : Values P (CMat s.rank s.rows)
  tail : Fin s.resolved → Values P (Vec 5)
  rowMap : Values P (CMat s.rows s.columns)
  gauge : Values P (CMat s.columns s.gauges)
  head : Values P (CMat s.columns s.resolved)
  pressureMatrix : Fin 6 → Values P (CMat s.pressure s.columns)
  pressureSource : Fin 3 → Fin s.modes → Fin 12 → Fin (s.degree + 1) →
    Values P (CMat s.pressure (s.degree + 1))

def CellMaps.regions (a : CellMaps P s) : List (Region P Queries) :=
  [rowOwnership a.owners a.expected, positiveVector a.leak, positiveVector a.strain,
    positiveVector a.velocity, AssemblyEntryChecksNative.kappa a.kappa, factor a.remainder a.weights,
    product a.rowMap a.gauge, product a.rowMap a.head] ++
    (List.finRange s.resolved).map (fun i => AssemblyEntryChecksNative.tail (a.tail i)) ++
    (List.finRange 6).map (fun i => vanish (a.pressureMatrix i)) ++
    (List.finRange 3).flatMap (fun f => (List.finRange s.modes).flatMap (fun i =>
      (List.finRange 12).flatMap (fun j => (List.finRange (s.degree + 1)).map (fun u =>
        vanish (a.pressureSource f i j u)))))

def regions {shape : Fin n → CellShape} (a : ∀ K, CellMaps P (shape K)) : List (Region P Queries) :=
  (List.finRange n).flatMap (fun K => (a K).regions)

def certificate {shape : Fin n → CellShape} (a : ∀ K, CellMaps P (shape K)) : Certificate P Queries :=
  TreeCandidate.Program.certificate (regions a)

end AlpogeBuckmaster.Translation.AssemblyEntryChecksNative
