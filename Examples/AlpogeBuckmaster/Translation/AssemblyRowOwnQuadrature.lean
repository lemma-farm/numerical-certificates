import Translation.AssemblyRowOwnFaces
import Translation.AssemblyRowOwnVolume

namespace AlpogeBuckmaster.Translation.AssemblyRows
open Breakdown.CertCell Breakdown.CellCert.CellAnalysis Breakdown.CellCert.CellFormula
open Breakdown.CertCell.CellCalculus
open EnergyLeaf
noncomputable section

/-- The same physical basis table used by the energy form supplies the
volume coefficients. Gradient and pressure face rows use the layout's faces. -/
def finiteOwnRowVector (L : CellLayout) (basis : BasisTables count) (k freq : ℝ)
    (φ : Fin 3 → CellPoly) : L.Datum → ℂ :=
  let B : CellLayout := { L with bases := basis.decode }
  Sum.elim (fun i => finiteOwnStrainRow B k φ i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2)
    (Sum.elim (fun i => finiteOwnVelocityRow B freq (φ i.2.1) i.2.2.1 i.2.2.2)
      (Sum.elim (fun _ => 0)
        (Sum.elim (fun i => finiteSideGradRow L φ i.2.1 i.2.2.1 i.2.2.2)
          (Sum.elim (fun i => finiteSidePresRow L φ i.2.1 i.2.2)
            (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (fun _ => 0)))))))

theorem finiteOwnRowVector_eq (L : CellLayout) (basis : BasisTables count) (k freq : ℝ)
    (φ : Fin 3 → CellPoly) (matched : basis.Matches L.bases) (degree : L.degCoef < count) :
    finiteOwnRowVector L basis k freq φ = ownRowVector L k freq φ := by
  let B : CellLayout := { L with bases := basis.decode }
  have box_eq : B.box = L.box := rfl
  have basisValue_eq (j l : ℕ) (hj : j < count) (hl : l < count) :
      basisValue B.bases j l = basisValue L.bases j l := by
    funext p
    have hr := congrArg (Polynomial.eval p.1) (BasisTables.radialPoly_eq matched hj)
    have hz := congrArg (Polynomial.eval p.2) (BasisTables.heightPoly_eq matched hl)
    simp only [radialPoly_eval] at hr
    simp only [heightPoly_eval] at hz
    simp only [basisValue, B, hr, hz]
  have strain (a b : Fin 3) (j l : Fin (L.degCoef + 1)) :
      ownStrainRow B k φ a b j l = ownStrainRow L k φ a b j l := by
    have hj : j.val < count := (Nat.le_of_lt_succ j.isLt).trans_lt degree
    have hl : l.val < count := (Nat.le_of_lt_succ l.isLt).trans_lt degree
    simp only [ownStrainRow, basisValue_eq j l hj hl, box_eq]
  have velocity (a : Fin 3) (j l : Fin L.degCoef) :
      ownVelocityRow B freq φ a j l = ownVelocityRow L freq φ a j l := by
    have hj := j.isLt.trans degree
    have hl := l.isLt.trans degree
    simp only [ownVelocityRow, basisValue_eq j l hj hl, box_eq]
  funext d
  rcases d with (s | (v | (s | (g | (p | (c | (c | e)))))))
  · exact (finiteOwnStrainRow_eq B k φ s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2).trans
      (strain s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2)
  · exact (finiteOwnVelocityRow_eq B freq φ v.2.1 v.2.2.1 v.2.2.2).trans
      (velocity v.2.1 v.2.2.1 v.2.2.2)
  · rfl
  · exact finiteSideGradRow_eq L φ g.2.1 g.2.2.1 g.2.2.2
  · exact finiteSidePresRow_eq L φ p.2.1 p.2.2
  · rfl
  · rfl
  · rfl

end
end AlpogeBuckmaster.Translation.AssemblyRows
