import Translation.AdjointDefectNativeRadial
import Translation.AdjointDefectNativeEnergyPrograms
import Translation.AdjointDefectNativeMatrixChecks
import Translation.AdjointDefectNativeLipschitz
import Translation.AdjointDefectNativePrograms
import Translation.AdjointDefectFreeValue
import Translation.AdjointDefectParameterView
import Translation.CellReductionJoin

namespace AlpogeBuckmaster.Translation.InstanceData.Reduction.Native

open NumericalCertificates RealNode Breakdown AdjointDefectEnclosure
open PotentialEvaluation (cylindricalField)
open private secantBundlePremise from Translation.AdjointDefectSecantBundle
open private fold_mem from Translation.AdjointDefectEnergyBundle

noncomputable section

attribute [local irreducible] CellMesh.certificate RowFamily.certificate
  LinkedPotentials.certificate Reduction.certificate

/-- The only new witness data are radial heights and pin Lipschitz bounds.
All caps, knots and analytic samples are fixed by the native reduction. -/
structure AdjointDefectLayout (s : Reduction.Layout n width c e m) (P : TensorTy) where
  heights : Fin (parameters s) → AdjointDefectScalars.Cap → TensorMap [P] [Vec (adjointProfiles s+2)]
  freeHeights : Fin (parameters s) → Fin (parameters s) → TensorMap [P] [Vec (adjointProfiles s+2)]
  pinLipschitz : Fin (parameters s) → TensorMap [P] [R0]

private def rowRadial (s : Reduction.Layout n width c e m) (a : Sources s P) (l : AdjointDefectLayout s P)
    (j : Fin (parameters s)) (c : AdjointDefectScalars.Cap) : EnergyLayout P (adjointProfiles s) (parameters s) :=
  nativeDefectRadial s a (l.heights j c) (AdjointDefectScalars.energyCap a.adjointDefects j c)

private def freeRadial (s : Reduction.Layout n width c e m) (a : Sources s P) (l : AdjointDefectLayout s P)
    (j i : Fin (parameters s)) : EnergyLayout P (adjointProfiles s) (parameters s) :=
  nativeDefectRadial s a (l.freeHeights j i) (AdjointDefectScalars.freeDualCap a.adjointDefects j i)

private def rowEnergyLayouts (s : Reduction.Layout n width c e m) (a : Sources s P) (l : AdjointDefectLayout s P)
    (j : Fin (parameters s)) : List (EnergyLayout P (adjointProfiles s) (parameters s)) :=
  let r := rowRadial s a l j
  [nativeThetaLayout s a j (r .theta),r .phiGrad,nativeFluxLayout s a j (r .flux),r .remainder,
    freeValueLayout (r .freeValue) a.adjointDefects j
      (fun i => projectField (nativeDefectParam s a) (nativeTangentValue s a i)) (nativeAdjointValue s a j),
    nativeTimeLayout s a j (r .timeDual),
    nativePinErrorLayout s a j (r .pinError),r .pinRound] ++
  (List.finRange (parameters s)).map (freeRadial s a l j)

private def rowSecants (s : Reduction.Layout n width c e m) (a : Sources s P) (l : AdjointDefectLayout s P)
    (j : Fin (parameters s)) : List (EnergyLayout P (adjointProfiles s) (parameters s) ×
      TensorMap (ParameterSecantQuery P (parameters s)) [Vec 3]) :=
  (rowRadial s a l j .remainder,projectSecant (nativeDefectParam s a) (nativeCentreSecant s a j)) ::
    (List.finRange (parameters s)).map (fun i => (freeRadial s a l j i,projectSecant (nativeDefectParam s a) (nativeFreeSecant s a j i)))

private def rowBundle (s : Reduction.Layout n width c e m) (a : Sources s P) (l : AdjointDefectLayout s P)
    (j : Fin (parameters s)) : Certificate P (FullTests (parameters s)) :=
  secantBundle (rowEnergyLayouts s a l j) (nativeAdjointBudget s a) j (rowSecants s a l j)

private def phiMatrixCheck (s : Reduction.Layout n width c e m) (a : Sources s P) (l : AdjointDefectLayout s P)
    (j : Fin (parameters s)) : Region P (FullTests (parameters s)) :=
  nativePointMatrixCheck (rowRadial s a l j .phiGrad) (linkedPrefix s a) (phiField (nativePotentialLayout s) j)
    (zeroPrediction _) 1

private def pinMatrixCheck (s : Reduction.Layout n width c e m) (a : Sources s P) (l : AdjointDefectLayout s P)
    (j i : Fin (parameters s)) : Region P (FullTests (parameters s)) :=
  let p := nativePotentialLayout s
  nativePointMatrixCheck (rowRadial s a l j .pinRound) (linkedPrefix s a)
    (cylindricalField (PotentialEntry.cylindrical p i) ProfileKey.azimuthOrder)
    (PinCartesian.matrix p i ProfileKey.azimuthOrder) (parameters s)

private def rowRegion (s : Reduction.Layout n width c e m) (a : Sources s P) (l : AdjointDefectLayout s P)
    (j : Fin (parameters s)) : Region P (FullTests (parameters s)) :=
  (rowBundle s a l j).conclusion.inter ((phiMatrixCheck s a l j).inter
    (((List.finRange (parameters s)).map (pinMatrixCheck s a l j)).foldr Region.inter ⟨[], .ret .nil⟩))

/-- The same parent supplies all active adjoint checks. The independent
pair-of-points query for pin regularity keeps its own premise. -/
def nativeAdjointRows (s : Reduction.Layout n width c e m) (a : Sources s P) (l : AdjointDefectLayout s P) :=
  CellReduction.join (CellReduction.identityView P) (CellReduction.identityView P)
    (activeRowCertificate (nativePotentialLayout s).active (rowRegion s a l))
    (nativePinLipschitz s a l.pinLipschitz)

/-- The native reduction and the defect rows check one candidate. -/
def withAdjointDefectChecks (s : Reduction.Layout n width c e m) (a : Sources s P) (l : AdjointDefectLayout s P) :=
  CellReduction.join a.reduction (CellReduction.identityView P) (Reduction.certificate s) (nativeAdjointRows s a l)

private def rootRowsWitness (s : Reduction.Layout n width c e m) (a : Sources s P) (l : AdjointDefectLayout s P)
    (w : (nativeAdjointRows s a l).witness) :
    (activeRowCertificate (nativePotentialLayout s).active (rowRegion s a l)).witness :=
  CellReduction.firstWitness (CellReduction.identityView P) (CellReduction.identityView P) _ _ w

private def rootPinWitness (s : Reduction.Layout n width c e m) (a : Sources s P) (l : AdjointDefectLayout s P)
    (w : (nativeAdjointRows s a l).witness) : (nativePinLipschitz s a l.pinLipschitz).witness :=
  CellReduction.lastWitness (CellReduction.identityView P) (CellReduction.identityView P) _ _ w

private def nativeRowWitness (s : Reduction.Layout n width c e m) (a : Sources s P) (l : AdjointDefectLayout s P)
    (w : (nativeAdjointRows s a l).witness) (j : Fin (parameters s)) (hj : j ∈ (nativePotentialLayout s).active) :
    (rowBundle s a l j).witness :=
  let row := activeRowWitness _ _ (rootRowsWitness s a l w) j hj
  ⟨w.val,fun xs h => (Region.inter_mem _ _ _ _).1 (row.property xs h) |>.1⟩

set_option maxHeartbeats 950000 in
private theorem nativeMatrixPass (s : Reduction.Layout n width c e m) (a : Sources s P) (l : AdjointDefectLayout s P)
    (w : (nativeAdjointRows s a l).witness) (j : Fin (parameters s)) (hj : j ∈ (nativePotentialLayout s).active)
    (q : Fin (parameters s) → ℝ) (σ : ℝ) (y : Space) (h ε : ℝ) (hh : h ∈ Set.Ioo (0 : ℝ) 1) (he : 0 < ε) :
    let query := adjointDefectQuery q σ y h ε
    (phiMatrixCheck s a l j).Mem w.val query ∧ ∀ i, (pinMatrixCheck s a l j i).Mem w.val query := by
  intro query
  let row := activeRowWitness _ _ (rootRowsWitness s a l w) j hj
  let tail : Tuple Tensor [Vec (parameters s),R0,Vec 3] :=
    .cons (fun u => q (u 0)) (.cons (fun _ => σ) (.cons (ShiftEnclosure.vectorTensor y) .nil))
  have hp := secantBundlePremise (rowEnergyLayouts s a l j) (nativeAdjointBudget s a) j
    (rowSecants s a l j) w.val ε tail h he hh
  have possible := row.property query hp
  have checked := (Region.inter_mem _ _ _ _).1 ((Region.inter_mem _ _ _ _).1 possible).2
  refine ⟨checked.1,fun i => fold_mem _ _ _ _ checked.2 _ ?_⟩
  exact List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩

end
end AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
