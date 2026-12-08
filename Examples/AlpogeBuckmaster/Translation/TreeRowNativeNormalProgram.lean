import Translation.TreeRowNativeReasonData
import Translation.TreeRowNativeNormalPoly

namespace AlpogeBuckmaster.Translation.TreeRowNative

open NumericalCertificates RealNode EnergyLeaf
open CellCalculusRecord (FiniteLayout NativeVar)
open TreeCandidate.Program
open private nativeLayout from Translation.TreeRowNativeNormalAddress
noncomputable section

variable {shift : RowShift.Layout n} {K : Fin n} {a : NativeVar shift K}
variable {l : FiniteLayout Q shift k} {p : TreeCandidate.Static.Plan l}

variable (f : NormalPlan P shift K a degree)

private def NormalPlan.testDegree : Fin (max (nativeLayout shift K a).degSide degree + 1) :=
  f.address.degree.castLE (Nat.succ_le_succ (le_max_left _ _))

private def NormalPlan.momentDegree (_ : NormalPlan P shift K a degree) : Fin (max (nativeLayout shift K a).degSide degree + 1) :=
  ⟨degree, Nat.lt_succ_of_le (le_max_right _ _)⟩

private def NormalPlan.sources (cell : Values P Q) (tree : Values P p.Data)
    (coef : Values P (Vec (degree + 1))) : NormalSources P p.slaved (degree + 1) :=
  NormalSources.ofFace p cell tree (f.address.rows f.bound) coef f.address.tag
    f.address.mode f.basis f.testDegree

def NormalPlan.regions (z : Plan p) (cell : Values P Q) (tree : Values P p.Data)
    (coef : Values P (Vec (degree + 1))) : List (Region P (Tests p.width)) :=
  normalPolynomialRegion f.basis f.testDegree f.momentDegree coef f.address.radial ::
    (f.sources cell tree coef).region f.address.radial ::
    (faceBasisRegions (faceOn (l := l) cell K f.address.tag) f.basis ++
      f.address.rankRegions f.bound z tree)

/-- The coefficient view comes from the same branch the compiler tests. -/
def Code.normalCoefficients {c : Code p K a} (m : c.Sources P) (tag : c = .normal degree) :
    Values P (Vec (degree + 1)) :=
  cast (congrArg (fun c : Code p K a => c.Sources P) tag) m

end
end AlpogeBuckmaster.Translation.TreeRowNative
