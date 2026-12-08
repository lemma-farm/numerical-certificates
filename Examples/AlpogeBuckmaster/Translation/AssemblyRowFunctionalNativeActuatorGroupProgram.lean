import Translation.AssemblyRowFunctionalNativeGroups
import Translation.AssemblyRowFunctionalNativeActuatorResidual

namespace AlpogeBuckmaster.Translation.AssemblyRows.NativeProgram
open NumericalCertificates RealNode ComplexNode Breakdown Breakdown.CertCell
open Breakdown.CertCell.Assembly Breakdown.CellCert.CellAnalysis
open InstanceModel
open private groupComponent_eq groupPoly from Translation.AssemblyRowFunctionalNativeGroups
noncomputable section

variable {D : CellLayerData k C e m} {R : CellCalculus.CellCalculusEntry D}

def modelVector (curl : Bool) (s : Layout n) (data : TensorMap [P] [Data s])
    (walls : TensorMap [P] [Vec 4]) (K : Fin n) (label : Label) : TensorMap (P :: Tests) [CVec 3] :=
  if curl then modelSample s data walls K .vorticity label else modelSample s data walls K .velocity label

/-- The finite group loop reads the original model block for each selected harmonic. -/
def groupModelTerms (curl : Bool) (s : Layout n) (data : TensorMap [P] [Data s])
    (walls : TensorMap [P] [Vec 4]) (K : Fin n) (m : ℕ) (labels : Finset Label) :
    List (TensorMap (P :: Tests) [CVec 3]) :=
  labels.toList.map fun ι => groupWave m ι (modelVector curl s data walls K ι)

theorem groupModel_at (curl : Bool) (s : Layout n) (data : TensorMap [P] [Data s])
    (walls : TensorMap [P] [Vec 4]) (K : Fin n) (m : ℕ) (labels : Finset Label)
    (w : Tensor P) (u v σ θ ε : ℝ) (j : Fin 3) :
    let box := CellLeafQuery.decodeBox walls w
    let p := CellLeafQuery.point box u v
    vectorAt (groupSum (groupModelTerms curl s data walls K m labels))
        (.cons w (inputs u v σ θ ε)) j =
      ∑ ι ∈ labels, labelPhase m ι σ θ *
        (polynomial s (read data w) K (if curl then .vorticity else .velocity) ι j.val).eval box p := by
  intro box p
  rw [groupSum_at]
  unfold groupModelTerms
  rw [List.map_map, Finset.sum_map_toList]
  apply Finset.sum_congr rfl
  intro ι _
  rw [Function.comp_apply, groupWave_at]
  congr 1
  cases curl
  · exact modelSample_at s data walls K .velocity ι w u v σ θ ε j
  · exact modelSample_at s data walls K .vorticity ι w u v σ θ ε j

theorem groupModelCoefficient (curl : Bool) (s : Layout n) (data : Tensor (Data s))
    (D : CellLayerData k C e m) (count : D.mesh.count = n) (K : Fin D.mesh.count) (ι : Label) (j : Fin 3) :
    polynomial s data (K.cast count) (if curl then .vorticity else .velocity) ι j.val =
      groupPoly curl (withModel s data D count) K ι j := by
  subst n
  cases curl <;> rfl

/-- Link the static harmonic list, original modal data and packed cap to the
same group entry in the paper assembly. -/
theorem group_of_projection {Q : CouplingEntries D R} (K : Fin D.mesh.count)
    (g : Fin (Q.potential K).groupCount) (curl : Bool)
    (s : Layout n) (data : TensorMap [P] [Data s]) (walls : TensorMap [P] [Vec 4])
    (K' : Fin n) (labels : Finset Label) (cap : TensorMap [P] [R0])
    (regions : List (Region P Tests)) (w : (certificate regions).witness)
    (sameBox : CellLeafQuery.decodeBox walls w.val = D.mesh.box K)
    (sameLabels : labels = (Q.potential K).groupHarmonics g)
    (sameCap : scalar cap w.val = groupCap curl Q K g)
    (samePoly : ∀ ι ∈ labels, ∀ j : Fin 3,
      polynomial s (read data w.val) K' (if curl then .vorticity else .velocity) ι j.val =
        groupPoly curl D K ι j)
    (pass : groupCheck (groupModelTerms curl s data walls K' D.azimuthOrder labels) cap ∈ regions) :
    ∀ p ∈ (D.mesh.box K).rect, ∀ σ θ ε : ℝ, 0 < ε →
      allPositive [[]] ((WeightEnclosure.amplitudeRows 3).eval
        (WeightEnclosure.amplitudeArguments
          (groupValue ((Q.potential K).groupHarmonics g) (groupComponent curl D K p) D.azimuthOrder σ θ)
          |groupCap curl Q K g| ε)) := by
  intro p hp σ θ ε hε
  obtain ⟨u,v,hp⟩ := CellLeafQuery.exists_point (D.mesh.box K) hp
  let terms := groupModelTerms curl s data walls K' D.azimuthOrder labels
  have h := (groupCheck_mem terms cap w.val u v σ θ ε).1 (project regions w _ pass u v σ θ ε hε)
  have eq : vectorAt (groupSum terms) (.cons w.val (inputs u v σ θ ε)) =
      groupValue ((Q.potential K).groupHarmonics g) (groupComponent curl D K p) D.azimuthOrder σ θ := by
    funext j
    change vectorAt (groupSum (groupModelTerms curl s data walls K' D.azimuthOrder labels))
      (.cons w.val (inputs u v σ θ ε)) j = _
    rw [groupModel_at,sameBox,hp,groupValue_eq,← sameLabels]
    apply Finset.sum_congr rfl
    intro ι hι
    rw [samePoly ι hι j,groupComponent_eq]
  rwa [eq,sameCap] at h

end
end AlpogeBuckmaster.Translation.AssemblyRows.NativeProgram
