import Translation.InstanceDataReductionNativeRows
import Translation.InstanceDataReductionNativeGlobalViews
import Translation.TreeGaugeNativeDictionarySchedule
import Translation.TreeRowNativeEmbeddingProgram

namespace AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
open NumericalCertificates Breakdown.CertCell TreeCandidate.Program
noncomputable section

variable (s : Reduction.Layout n width c e m) (a : Sources s P) (v : InputLayout s a)
  (g : TreeGaugePhysical.NativeLayout v.tree v.keys)

def InputLayout.baseRowRegions : List (Region P (TreeCandidate.Program.Tests v.tree.width)) :=
  g.withDictionaryRegions v.treeInput ++
    v.rowPlan.globalRegions v.treeInput (v.globalScalars s a) ++ [v.rowPlan.embeddingRegion v.treeInput]

/-- Base row and gauge checks share the physical dictionary, the tree
embedding, and the scalar projections of the original input. -/
def InputLayout.baseRowCertificate : Certificate P (TreeCandidate.Program.Tests v.tree.width) :=
  TreeCandidate.Program.certificate (v.baseRowRegions s a g)

def InputLayout.baseGaugePass (w : (v.baseRowCertificate s a g).witness) :
    (g.withDictionary v.treeInput).witness :=
  subWitness w (fun _ hr => List.mem_append_left _ (List.mem_append_left _ hr))

end
end AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
