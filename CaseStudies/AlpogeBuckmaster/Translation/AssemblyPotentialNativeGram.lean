import Translation.AssemblyPotentialNativeMoments
import Translation.AssemblyGammaNativeResiduals

namespace AlpogeBuckmaster.Translation.AssemblyPotential
open NumericalCertificates RealNode ComplexNode Matrix
open AssemblyElimination
open AssemblyGamma (keptRestriction keptRestriction_eval)
open private matrixEntries from Translation.AssemblyGammaNativeResiduals
noncomputable section

/-- Restrict the residual read by the potential certificate to the exact
finite column coordinates. The resulting matrix has real entries. -/
def restrictedGram (rows width : ℕ) (range : TensorMap [P] [CMat rows width])
    (residual : TensorMap [P] [CMat rows rows]) : TensorMap [P] [CMat width width] :=
  (range.pairMaps residual).pipeMaps (keptRestriction rows width)

private def gramArgs (data : TensorMap [P] [CMat width width]) :
    TensorMap [P,R0,CVec width] [CMat width width,R0,CVec width] :=
  let parent : TensorMap [P,R0,CVec width] [P] := .ret (.cons .here .nil)
  let query : TensorMap [P,R0,CVec width] [R0,CVec width] := .ret (.cons (.next .here) (.cons (.next (.next .here)) .nil))
  (parent.pipeMaps data).pairMaps query

/-- Apply the existing weak matrix test after the two computed parent
projections have been restricted to the native row range. -/
def restrictedGramCertificate (rows width : ℕ) (range : TensorMap [P] [CMat rows width])
    (residual : TensorMap [P] [CMat rows rows]) : Certificate P [R0,CVec width] :=
  let args := gramArgs (restrictedGram rows width range residual)
  let raw := weakForm width
  ⟨⟨raw.premise.shapes,args.pipeMaps raw.premise.residuals⟩,
    ⟨raw.conclusion.shapes,args.pipeMaps raw.conclusion.residuals⟩⟩

private theorem restriction_reindex {V : Type} [Fintype V] (e : V ≃ Fin n)
    (B : Matrix V (Fin r) ℂ) (H : Matrix V V ℂ) :
    (B.submatrix e.symm id)ᴴ * H.submatrix e.symm e.symm * B.submatrix e.symm id = Bᴴ * H * B := by
  change Bᴴ.submatrix id e.symm * H.submatrix e.symm e.symm * B.submatrix e.symm id = _
  rw [submatrix_mul_equiv,submatrix_mul_equiv]
  rfl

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
