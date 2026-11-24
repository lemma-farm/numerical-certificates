import Translation.AssemblyPotentialNativeMomentKernel
import Translation.AssemblyPotentialNativeMoments
import Translation.AssemblyGammaNativeResiduals

namespace AlpogeBuckmaster.Translation.AssemblyPotential
open NumericalCertificates RealNode ComplexNode Matrix
open AssemblyElimination
open AssemblyGamma (keptRestriction keptRestriction_eval)
open private matrixEntries restriction_reindex from Translation.AssemblyGammaNativeResiduals
open private gramArgs from Translation.AssemblyPotentialNativeMomentKernel
noncomputable section

theorem restrictedGram_eval {V : Type} [Fintype V] (e : V ≃ Fin n)
    (B : Matrix V (Fin r) ℂ) (H : Matrix V V ℂ)
    (range : TensorMap [P] [CMat n r]) (residual : TensorMap [P] [CMat n n]) (w : Tensor P)
    (hB : range.eval (.cons w .nil) = .cons (matrixEntries (B.submatrix e.symm id)) .nil)
    (hH : residual.eval (.cons w .nil) = .cons (matrixTable e H) .nil) :
    (restrictedGram n r range residual).eval (.cons w .nil) =
      .cons (matrixTable (Equiv.refl _) (gramOnRange B H)) .nil := by
  unfold restrictedGram
  simp only [TensorMap.pipeMaps_eval,TensorMap.pairMaps_eval,hB,hH,Tuple.append]
  change (keptRestriction n r).eval (.cons (matrixEntries (B.submatrix e.symm id))
    (.cons (matrixEntries (H.submatrix e.symm e.symm)) .nil)) = _
  rw [keptRestriction_eval,restriction_reindex]
  rfl

private theorem gramArgs_eval (data : TensorMap [P] [CMat r r]) (w : Tensor P)
    (H : Tensor (CMat r r)) (reads : data.eval (.cons w .nil) = .cons H .nil)
    (q : Tuple Tensor [R0,CVec r]) :
    (gramArgs data).eval (.cons w q) = .cons H q := by
  cases q with
  | cons ε rest =>
    cases rest with
    | cons v tail =>
      cases tail
      simp only [gramArgs,TensorMap.pairMaps_eval,TensorMap.pipeMaps_eval]
      change (data.eval (.cons w .nil)).append (.cons ε (.cons v .nil)) = _
      rw [reads]
      rfl

theorem restrictedGramCertificate_sound {V : Type} [Fintype V] (e : V ≃ Fin n)
    (B : Matrix V (Fin r) ℂ) (H : Matrix V V ℂ)
    (range : TensorMap [P] [CMat n r]) (residual : TensorMap [P] [CMat n n]) (w : Tensor P)
    (hB : range.eval (.cons w .nil) = .cons (matrixEntries (B.submatrix e.symm id)) .nil)
    (hH : residual.eval (.cons w .nil) = .cons (matrixTable e H) .nil)
    (pass : let cert := restrictedGramCertificate n r range residual
      IncludedAt w cert.premise cert.conclusion) :
    AssemblyCellBlocks.Passes (weakForm r) (matrixTable (Equiv.refl _) (gramOnRange B H)) := by
  have reads := restrictedGram_eval e B H range residual w hB hH
  intro q hq
  have program := gramArgs_eval (restrictedGram n r range residual) w _ reads q
  have pre : (restrictedGramCertificate n r range residual).premise.Mem w q := by
    simpa only [restrictedGramCertificate,Region.Mem,TensorMap.pipeMaps_eval,program] using hq
  have checks := pass q pre
  simpa only [restrictedGramCertificate,Region.Mem,TensorMap.pipeMaps_eval,program] using checks

end
end AlpogeBuckmaster.Translation.AssemblyPotential
