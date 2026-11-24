import Translation.AssemblyRowFunctionalNativeOwnVolume
import Translation.AssemblyRowFunctionalNativeFacesLayout
import Translation.AssemblyRowOwnQuadrature

namespace AlpogeBuckmaster.Translation.AssemblyRows
open NumericalCertificates RealNode ComplexNode EnergyLeaf
open Breakdown.CertCell Breakdown.CellCert.CellAnalysis Breakdown.CellCert.CellFormula
open Breakdown.CertCell.CellCalculus
open TreeCandidate.Program (Values read)
open CellReductionCredit (ScalarMap scalarAt scalarCoord constant boxAt wallTuple)
open CellReductionPivot (Poly binary Arithmetic)
open private boxAt_eval from Translation.CellReductionCreditCover
open private faceTestPoly from Translation.AssemblyRowOwnFaces
noncomputable section

def OwnVolumeViews.fromWalls (walls : TensorMap [P] [R0,R0,R0,R0])
    (radial height : Values P (Mat count count)) : OwnVolumeViews P count :=
  ⟨radial, height, boxAt walls 0, boxAt walls 1, boxAt walls 2, boxAt walls 3⟩

theorem OwnVolumeViews.fromWalls_box (walls : TensorMap [P] [R0,R0,R0,R0])
    (radial height : Values P (Mat count count)) (w : Tensor P) (K : CellBox)
    (hw : walls.eval (.cons w .nil) = wallTuple K) :
    (fromWalls walls radial height).box w = K := by
  unfold fromWalls box
  rw [boxAt_eval walls w K hw 0, boxAt_eval walls w K hw 1,
    boxAt_eval walls w K hw 2, boxAt_eval walls w K hw 3]
  rfl

def rowPiMap : ScalarMap P :=
  tensorMap [_w] =>
    letTensor value : R0 := ∑ᵀ over [] => Expr.pi;
    yieldTensors [value]

@[simp] theorem rowPiMap_eval (w : Tensor P) : scalarAt (rowPiMap : ScalarMap P) w = Real.pi := rfl

/-- The time mode uses the exact shared π and model period inverse. -/
def rowTimeFrequency (pi inversePeriod : ScalarMap P) (time : ℤ) : ScalarMap P :=
  binary .mul (binary .mul (binary .mul (constant 2) pi) (constant time)) inversePeriod

@[simp] theorem rowTimeFrequency_eval (pi inversePeriod : ScalarMap P) (time : ℤ) (w : Tensor P) :
    scalarAt (rowTimeFrequency pi inversePeriod time) w =
      2 * scalarAt pi w * (time : ℝ) * scalarAt inversePeriod w := by
  simp [rowTimeFrequency, Arithmetic.scalar]

/-- A fixed side address selects its physical face geometry and unweighted basis row. -/
structure OwnFaceViews (P : TensorTy) (segs psegs degSide : ℕ) where
  gradientGeometry : Fin segs → RowFaceGeometry P
  gradientBasis : Fin segs → Fin (degSide+1) → Poly P
  pressureGeometry : Fin psegs → RowFaceGeometry P
  pressureBasis : Fin psegs → Fin degSide → Poly P

structure OwnFaceViews.Matches (L : CellLayout)
    (f : OwnFaceViews P L.segCount L.presCount L.degSide) (w : Tensor P) : Prop where
  gradientGeometry : ∀ s, (f.gradientGeometry s).Matches w L.box (L.segment s)
  gradientBasis : ∀ s j, (f.gradientBasis s j).decode w = faceTestPoly (L.segment s) j.val
  pressureGeometry : ∀ s, (f.pressureGeometry s).Matches w L.box (L.presSegment s)
  pressureBasis : ∀ s j, (f.pressureBasis s j).decode w = faceTestPoly (L.presSegment s) j.val

/-- Select the own-mode quadrature from the same datum address used in the row map. -/
def nativeOwnRowVector (v : OwnVolumeViews P count) (f : OwnFaceViews P segs psegs side)
    (test : Fin 3 → Values P (CMat (d+1) (d+1))) (azimuth frequency : ScalarMap P) :
    CellDatum modes degCoef side segs psegs corners → RowComplexMap P
  | .inl i => v.strain test azimuth i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2
  | .inr (.inl i) => v.velocity (test i.2.1) frequency i.2.2.1 i.2.2.2
  | .inr (.inr (.inr (.inl i))) =>
    nativeFaceRow (f.gradientGeometry i.2.1) (f.gradientBasis i.2.1 i.2.2.2) (test i.2.2.1) false
  | .inr (.inr (.inr (.inr (.inl i)))) =>
    let g := f.pressureGeometry i.2.1
    nativeFaceRow g (f.pressureBasis i.2.1 i.2.2) (test (if g.radial then 0 else 2)) true
  | _ => rowRealMap (constant 0)

theorem nativeOwnRowVector_eval (L : CellLayout) (basis : BasisTables count)
    (v : OwnVolumeViews P count) (f : OwnFaceViews P L.segCount L.presCount L.degSide)
    (test : Fin 3 → Values P (CMat (d+1) (d+1))) (azimuth frequency : ScalarMap P)
    (w : Tensor P) (φ : Fin 3 → CellPoly) (hφ : ∀ a, φ a = rowTestPolynomial (test a) w)
    (hK : v.box w = L.box) (hB : v.bases w = basis.decode) (hF : f.Matches L w)
    (valid : IsCellBox L.box) (slot : L.Datum) :
    rowComplexAt (nativeOwnRowVector v f test azimuth frequency slot) w =
      finiteOwnRowVector L basis (scalarAt azimuth w) (scalarAt frequency w) φ slot := by
  let B : CellLayout := { L with bases := basis.decode }
  have ht : φ = fun a => rowTestPolynomial (test a) w := funext hφ
  rcases slot with (s | (u | (s | (g | (p | (c | (c | e)))))))
  · rw [ht]
    exact v.strain_eval test azimuth s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2 w B hK hB valid
  · rw [ht]
    exact v.velocity_eval (test u.2.1) frequency u.2.2.1 u.2.2.2 w B hK hB valid
  · simp [nativeOwnRowVector, finiteOwnRowVector]
  · change rowComplexAt (nativeFaceRow (f.gradientGeometry g.2.1) (f.gradientBasis g.2.1 g.2.2.2)
      (test g.2.2.1) false) w = finiteSideGradRow L φ g.2.1 g.2.2.1 g.2.2.2
    rw [finiteSideGradRow_eq]
    exact nativeSideGradRow_eq _ _ _ w L φ g.2.1 g.2.2.1 g.2.2.2
      (hF.gradientGeometry g.2.1) (hF.gradientBasis g.2.1 g.2.2.2) (hφ _) scalarCoord
  · change rowComplexAt (nativeFaceRow (f.pressureGeometry p.2.1) (f.pressureBasis p.2.1 p.2.2)
      (test (if (f.pressureGeometry p.2.1).radial then 0 else 2)) true) w =
      finiteSidePresRow L φ p.2.1 p.2.2
    rw [(hF.pressureGeometry p.2.1).radial, finiteSidePresRow_eq]
    exact nativeSidePresRow_eq _ _ _ w L φ p.2.1 p.2.2
      (hF.pressureGeometry p.2.1) (hF.pressureBasis p.2.1 p.2.2) (hφ _) scalarCoord
  · simp [nativeOwnRowVector, finiteOwnRowVector]
  · simp [nativeOwnRowVector, finiteOwnRowVector]
  · simp [nativeOwnRowVector, finiteOwnRowVector]

end
end AlpogeBuckmaster.Translation.AssemblyRows
