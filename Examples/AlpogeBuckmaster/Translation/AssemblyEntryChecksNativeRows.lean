import Certificate.AssemblyEntryChecksNativeRows
import Translation.AssemblyEntryChecksNative

namespace AlpogeBuckmaster.Translation.AssemblyEntryChecksNative

open NumericalCertificates RealNode ComplexNode TreeCandidate.Program
open AssemblyCellBlocks AssemblyRows TreeGauge
noncomputable section

structure CellMaps.Passes {s : CellShape} (a : CellMaps P s) (w : Tensor P) : Prop where
  ownership : OwnershipChecks (read a.owners w) (read a.expected w)
  leak : ∀ o, 0 < read a.leak w o
  strain : ∀ o, 0 < read a.strain w o
  velocity : ∀ o, 0 < read a.velocity w o
  kappa : ∀ ε > 0, allPositive [[2]] (slackenedCosts.eval
    (.cons (read a.kappa w) (.cons (fun _ => ε) .nil)))
  weights : FactorChecks (read a.remainder w) (read a.weights w)
  tail : ∀ i, AssemblyCellBlocks.Passes (AssemblyElimination.weakTable 5) (read (a.tail i) w)
  gauge : EntriesVanish (productValue (read a.rowMap w) (read a.gauge w))
  head : EntriesVanish (productValue (read a.rowMap w) (read a.head w))
  pressureMatrix : ∀ i, EntriesVanish (read (a.pressureMatrix i) w)
  pressureSource : ∀ f i j u, EntriesVanish (read (a.pressureSource f i j u) w)

theorem CellMaps.passes {s : CellShape} (a : CellMaps P s) (w : Tensor P)
    (h : ∀ r ∈ a.regions, ∀ ε > 0, r.Mem w (tests (fun _ : Fin 0 => 0) ε)) :
    a.Passes w := by
  refine
    ⟨rowOwnership_sound _ _ w (h _ ?_), positiveVector_sound _ w (h _ ?_),
      positiveVector_sound _ w (h _ ?_), positiveVector_sound _ w (h _ ?_),
      kappa_sound _ w (h _ ?_), factor_sound _ _ w (h _ ?_),
      fun i => tail_sound _ w (h _ ?_), product_sound _ _ w (h _ ?_),
      product_sound _ _ w (h _ ?_), fun i => vanish_sound _ w (h _ ?_),
      fun f i j u => vanish_sound _ w (h _ ?_)⟩
  all_goals simp only [CellMaps.regions, List.mem_append]
  · exact Or.inl (by simp)
  · exact Or.inl (by simp)
  · exact Or.inl (by simp)
  · exact Or.inl (by simp)
  · exact Or.inl (by simp)
  · exact Or.inl (by simp)
  · exact Or.inl (by simp)
  · exact Or.inl (by simp)
  · exact Or.inl (by simp)
  · exact Or.inl (by simp)
  · exact Or.inr (List.mem_flatMap.mpr ⟨f, List.mem_finRange f,
      List.mem_flatMap.mpr ⟨i, List.mem_finRange i, List.mem_flatMap.mpr ⟨j,
        List.mem_finRange j, List.mem_map_of_mem (List.mem_finRange u)⟩⟩⟩)

theorem of_witness {shape : Fin n → CellShape} (a : ∀ K, CellMaps P (shape K))
    (w : (certificate a).witness) (K : Fin n) : (a K).Passes w.val :=
  (a K).passes w.val fun r hr ε he =>
    witness_mem _ w r (List.mem_flatMap.mpr ⟨K, List.mem_finRange K, hr⟩) _ ε he

end
end AlpogeBuckmaster.Translation.AssemblyEntryChecksNative
