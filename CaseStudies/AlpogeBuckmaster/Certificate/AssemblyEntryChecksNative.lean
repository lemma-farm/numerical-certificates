import Certificate.TreeCandidateProgramTools
import Certificate.AssemblyElimination
import Certificate.AssemblyRowOwnership
import Certificate.AssemblyRowWeights

namespace AlpogeBuckmaster.Translation.AssemblyEntryChecksNative

open NumericalCertificates RealNode ComplexNode TreeCandidate.Program

abbrev Queries := TreeCandidate.Program.Tests 0

variable {P : TensorTy} {ts : List TensorTy} {rows tests n rank cols middle : ℕ}

/-- Replay the kernels on projections of one parent, keeping the slack separate. -/
def withSlack (maps : Tuple (Values P) ts) :
    TensorMap (P :: Queries) (ts ++ [R0]) :=
  (static (collect maps)).pairMaps slack

def run {ss : List Shape} (maps : Tuple (Values P) ts)
    (kernel : TensorMap (ts ++ [R0]) (ss.map fun shape => (⟨.real, shape⟩ : TensorTy))) :
    Region P Queries :=
  fromKernel (withSlack maps) kernel

def rowOwnership (actual : Values P (Flags rows)) (expected : Values P (Flags tests)) : Region P Queries :=
  run (ss := [[rows], [tests]]) (.cons actual (.cons expected .nil))
    (AssemblyRows.ownership rows tests)

def positiveVector (a : Values P (Vec n)) : Region P Queries :=
  ⟨[[n]], static a⟩

def kappa (a : Values P (Vec 2)) : Region P Queries :=
  run (ss := [[2]]) (.cons a .nil) AssemblyRows.slackenedCosts

def factor (a : Values P (CMat rows rows)) (f : Values P (CMat rank rows)) : Region P Queries :=
  run (ss := [[rows, rows]]) (.cons a (.cons f .nil)) (AssemblyRows.factorResidual rows rank)

def tail (a : Values P (Vec n)) : Region P Queries :=
  ⟨(AssemblyElimination.weakTable n).conclusion.shapes,
    (withSlack (.cons a .nil)).pipeMaps (AssemblyElimination.weakTable n).conclusion.residuals⟩

def vanish (a : Values P (CMat rows cols)) : Region P Queries :=
  run (ss := [[rows, cols]]) (.cons a .nil) (TreeGauge.zeroEntries rows cols)

def product (a : Values P (CMat rows middle)) (b : Values P (CMat middle cols)) :
    Region P Queries :=
  vanish ((a.pairMaps b).pipeMaps (TreeGauge.complexProduct rows middle cols))

end AlpogeBuckmaster.Translation.AssemblyEntryChecksNative
