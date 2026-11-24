import Translation.AssemblyRowFunctionalNativeOwnVolume
import Translation.AssemblyRowFunctionalNativeBandReplay
import Translation.AssemblyRowCouplingQuadrature

namespace AlpogeBuckmaster.Translation.AssemblyRows

open NumericalCertificates ComplexNode TreeCandidate.Program
open Breakdown.CertCell Assembly CellCalculus Breakdown.CellCert.CellAnalysis Breakdown.CellCert.CellFormula
open EnergyLeaf Polynomial CellReductionPivot
open CellReductionCredit (constant constant_eval)
open private strainSlot velocitySlot from Translation.AssemblyRowCouplingQuadrature
noncomputable section

private def basisRadialWeight : CellReductionPivot.Poly P := CellReductionPivot.Poly.single 1 (constant 1)
private def basisHeightWeight : CellReductionPivot.Poly P := CellReductionPivot.Poly.single 0 (constant 1)

private theorem rowPairing_at {P : TensorTy} (v : OwnVolumeViews P count)
    (test : Values P (CMat (d+1) (d+1))) (j l : ℕ) (w : Tensor P)
    (valid : IsCellBox (v.box w)) :
    rowComplexAt (v.pair test j l basisRadialWeight basisHeightWeight) w =
      polynomialBasisPairing (v.box w) (X * radialPoly (v.bases w) j) (heightPoly (v.bases w) l)
        (rowTestPolynomial test w) := by
  rw [OwnVolumeViews.pair_eval _ _ _ _ _ _ _ valid]
  simp [ownTestPair, referenceRadial, referenceHeight, basisRadialWeight, basisHeightWeight,
    polynomialBasisPairing, separatedMoment, edgeMoment, rectMoment,
    valid.r_order.2.le, valid.z_order.2.le, ← C_mul_X_pow_eq_monomial, mul_comm X]

variable {Param : Type} {D : CellLayerData k Param nE nM} {R : CellCalculusEntry D}

def couplingColumnView (L : CellLayout) (v : OwnVolumeViews P count)
    (cross : Fin 12 → Values P (CMat (d+1) (d+1))) : L.Datum → RowComplexMap P :=
  let entry (j l : ℕ) (c : Fin 12) := v.pair (cross c) j l basisRadialWeight basisHeightWeight
  Sum.elim (fun x => entry x.2.2.2.1 x.2.2.2.2 (strainSlot x.2.1 x.2.2.1))
    (Sum.elim (fun x => entry x.2.2.1 x.2.2.2 (velocitySlot x.2.1))
      (fun _ => rowRealMap (constant 0)))

theorem couplingColumnView_at {A : AssemblyEntry D R} {degree : Fin D.mesh.count → ℕ}
    (degrees : CrossDegreeBounds A degree) (K : Fin D.mesh.count) (i : Fin (A.blocks K).rowCount)
    (ι : D.mesh.resolved K) (basis : BasisTables count) (v : OwnVolumeViews P count)
    (cross : Fin 12 → Values P (CMat ((degree K + degree K)+1) ((degree K + degree K)+1)))
    (w : Tensor P) (valid : IsCellBox (v.box w))
    (box : v.box w = D.mesh.box K) (bases : v.bases w = basis.decode)
    (coef : ∀ j, NativeBand.tableCoeff (read (cross j) w) =
      rowCrossCoefficients degrees K i ι.1 (Finset.mem_union_right _ ι.2) j)
    (slot : ((R.layouts K).layout ι.1).Datum) :
    rowComplexAt (couplingColumnView ((R.layouts K).layout ι.1) v cross slot) w =
      finiteCouplingRowVector degrees K i ι basis slot := by
  have eval (j l : ℕ) (c : Fin 12) :
      rowComplexAt (v.pair (cross c) j l basisRadialWeight basisHeightWeight) w =
        polynomialBasisPairing (D.mesh.box K) (X * radialPoly basis.decode j)
          (heightPoly basis.decode l)
          (AssemblyElimination.ofCoeff (rowCrossCoefficients degrees K i ι.1
            (Finset.mem_union_right _ ι.2) c)) := by
    rw [rowPairing_at _ _ _ _ _ valid, box, bases]
    exact congrArg (fun p => polynomialBasisPairing (D.mesh.box K) (X * radialPoly basis.decode j)
      (heightPoly basis.decode l) (AssemblyElimination.ofCoeff p)) (coef c)
  rcases slot with x | x | x
  · exact eval _ _ _
  · exact eval _ _ _
  · simp [couplingColumnView, finiteCouplingRowVector, constant_eval]

end
end AlpogeBuckmaster.Translation.AssemblyRows
