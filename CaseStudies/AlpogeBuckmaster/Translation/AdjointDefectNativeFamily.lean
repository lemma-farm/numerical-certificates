import Certificate.AdjointDefectNativeFamily
import Translation.AdjointDefectSecantBundle

namespace AlpogeBuckmaster.Translation.AdjointDefectEnclosure

open NumericalCertificates RealNode
open private fold_mem from Translation.AdjointDefectEnergyBundle

/-- Recover a checked active row on the exact same parent tensor. -/
def activeRowWitness (active : Finset (Fin k)) (row : Fin k → Region P (FullTests k))
    (w : (activeRowCertificate active row).witness) (j : Fin k) (hj : j ∈ active) :
    (Certificate.mk (activeRowCertificate active row).premise (row j)).witness :=
  ⟨w.val, fun xs h => fold_mem _ _ _ _ (w.property xs h) _
    (List.mem_map.mpr ⟨j,List.mem_filter.mpr ⟨List.mem_finRange j,decide_eq_true hj⟩,rfl⟩)⟩

end AlpogeBuckmaster.Translation.AdjointDefectEnclosure
