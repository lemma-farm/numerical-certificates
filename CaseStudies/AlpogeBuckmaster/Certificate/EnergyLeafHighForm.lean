import Certificate.EnergyLeafMomentMaps
import Certificate.EnergyLeafInverse
import Certificate.AssemblyRowFunctionalNativeOwnScalar

namespace AlpogeBuckmaster.Translation.EnergyLeaf

open NumericalCertificates RealNode ComplexNode

def complexFinSum (n : ℕ) (f : Fin n → ComplexMap P) : ComplexMap P :=
  complexSum (List.ofFn f)

private def scaled (r : RealMap P) (z : ComplexMap P) : ComplexMap P :=
  complexMul (realToComplex r) z

private def gramEntry (index : A ≃ Fin n) (gram : A → A → RealMap P)
    (i j : A) : ComplexMap P :=
  ((matrixEntries n fun u v => gram (index.symm u) (index.symm v)).pipeMaps (gramInverse n))
    |>.pipeMaps (AssemblyRows.rowCoefficient (index i) (index j))

private def rowForm (index : A ≃ Fin n) (rows : A → D → ComplexMap P)
    (gram : A → A → ComplexMap P) (d d' : D) : ComplexMap P :=
  complexFinSum n fun i => complexFinSum n fun j =>
    complexMul (complexMul (complexConj (rows (index.symm i) d))
      (gram (index.symm i) (index.symm j))) (rows (index.symm j) d')

private def testForm (index : A ≃ Fin n) (rows : A → D → ComplexMap P)
    (gram : A → A → RealMap P) (d d' : D) : ComplexMap P :=
  rowForm index rows (gramEntry index gram) d d'

private def pairRow (m : ComponentTestMomentMaps P Q A)
    (low : (Fin (Q+1) × Fin (Q+1)) → D → ComplexMap P) (i : A) (d : D) :
    ComplexMap P :=
  complexFinSum (Q+1) fun j => complexFinSum (Q+1) fun l => scaled (m.pair i (j,l)) (low (j,l) d)

private def radialOuterRow (m : ComponentMomentMaps P Q q)
    (low : (Fin (Q+1) × Fin (Q+1)) → D → ComplexMap P)
    (face : Fin 2 → Fin (q+1) → D → ComplexMap P)
    (jl : Fin Q × Fin (q+1)) (d : D) : ComplexMap P :=
  complexAdd (complexFinSum (q+1) fun t =>
    scaled (m.heightMoment jl.2 t)
      (complexAdd (scaled (m.radialEndpoint 1 jl.1) (face 1 t d))
        (scaled (m.radialEndpoint 0 jl.1) (face 0 t d))))
    (pairRow m.radialOuter low jl d)

private def heightOuterRow (m : ComponentMomentMaps P Q q)
    (low : (Fin (Q+1) × Fin (Q+1)) → D → ComplexMap P)
    (face : Fin 2 → Fin (q+1) → D → ComplexMap P)
    (jl : Fin (q+1) × Fin (Q+1)) (d : D) : ComplexMap P :=
  complexAdd (complexFinSum (q+1) fun t =>
    scaled (m.radialMoment jl.1 t)
      (complexAdd (scaled (m.heightEndpoint 1 jl.2) (face 1 t d))
        (scaled (m.heightEndpoint 0 jl.2) (face 0 t d))))
    (pairRow m.heightOuter low jl d)

private def combine (f g : Fin 3 → Fin 3 → ComplexMap P) : ComplexMap P :=
  complexFinSum 3 fun a => complexFinSum 3 fun b => complexMul (f a b) (g a b)

private def lowRowMap [DecidableEq D] (strainSlot : Fin 3 → Fin 3 → Fin (Q+1) → Fin (Q+1) → D)
    (C : Fin 3 → Fin 3 → ComplexMap P) (jl : Fin (Q+1) × Fin (Q+1)) (d : D) : ComplexMap P :=
  combine C fun a b => complexLiteral (if d = strainSlot a b jl.1 jl.2 then 1 else 0) 0

private def faceComp (C : Fin 3 → Fin 3 → ComplexMap P)
    (row : Fin 2 → Fin 3 → Fin 3 → Fin (q+1) → D → ComplexMap P)
    (e : Fin 2) (j : Fin (q+1)) (d : D) : ComplexMap P :=
  combine C fun a b => row e a b j d

private def frameTurnInt (c b : Fin 3) : ℤ :=
  if c = 1 ∧ b = 0 then 1 else if c = 0 ∧ b = 1 then -1 else 0

private def angularMap (k : ℤ) (C : Fin 3 → Fin 3 → ComplexMap P) (a' b' : Fin 3) :
    ComplexMap P :=
  combine C fun a b => complexLiteral
    (-(if a' = a then frameTurnInt b' b else 0) - (if b' = b then frameTurnInt a' a else 0))
    (if a' = a ∧ b' = b then k else 0)

private def unitMap (a b a' b' : Fin 3) : ComplexMap P :=
  complexLiteral (if a' = a ∧ b' = b then 1 else 0) 0

private def curlMap (i a b : Fin 3) : ComplexMap P :=
  complexLiteral
    (if (i.val,b.val,a.val) = (0,1,2) ∨ (i.val,b.val,a.val) = (1,2,0) ∨
        (i.val,b.val,a.val) = (2,0,1) then 1
      else if (i.val,b.val,a.val) = (0,2,1) ∨ (i.val,b.val,a.val) = (2,1,0) ∨
        (i.val,b.val,a.val) = (1,0,2) then -1 else 0) 0

private def componentEntry [DecidableEq D] (m : ComponentMomentMaps P Q q)
    (strainSlot : Fin 3 → Fin 3 → Fin (Q+1) → Fin (Q+1) → D)
    (radialFaceRow heightFaceRow : Fin 2 → Fin 3 → Fin 3 → Fin (q+1) → D → ComplexMap P)
    (k : ℤ) (C : Fin 3 → Fin 3 → ComplexMap P) (d d' : D) : ComplexMap P :=
  let rows := lowRowMap strainSlot C
  let angular := lowRowMap strainSlot (angularMap k C)
  let off := realSub (realLiteral 1) m.onAxis
  complexAdd (complexAdd (complexAdd (complexAdd (complexAdd
    (rowForm finProdFinEquiv rows (fun i j => realToComplex (m.radialProj i j)) d d')
    (scaled off (testForm finProdFinEquiv (pairRow m.radialInner rows) m.radialInner.gram d d')))
    (testForm finProdFinEquiv (radialOuterRow m rows (faceComp C radialFaceRow)) m.radialOuter.gram d d'))
    (rowForm finProdFinEquiv rows (fun i j => realToComplex (m.heightProj i j)) d d'))
    (scaled off (testForm finProdFinEquiv (pairRow m.heightInner rows) m.heightInner.gram d d')))
    (complexAdd
      (testForm finProdFinEquiv (heightOuterRow m rows (faceComp C heightFaceRow)) m.heightOuter.gram d d')
      (complexAdd
        (scaled m.onAxis (testForm finProdFinEquiv (pairRow m.angularAxis angular) m.angularAxis.gram d d'))
        (scaled off
          (complexAdd
            (rowForm finProdFinEquiv angular
              (fun i j => if i = j then realToComplex m.radiusInverse else complexLiteral 0 0) d d')
            (testForm finProdFinEquiv (pairRow m.angularOff angular) m.angularOff.gram d d')))))

def highEnergyEntry [DecidableEq D] {modes : Finset ℤ} (m : ComponentMomentMaps P Q q)
    (modeIndex : modes ≃ Fin nm)
    (strainSlot : modes → Fin 3 → Fin 3 → Fin (Q+1) → Fin (Q+1) → D)
    (radialFaceRow heightFaceRow : modes → Fin 2 → Fin 3 → Fin 3 → Fin (q+1) → D → ComplexMap P)
    (azimuthOrder : ℕ) (energyFloor vorticityFloor : RealMap P) (d d' : D) : ComplexMap P :=
  complexFinSum nm fun i =>
    let n := modeIndex.symm i
    let part := fun C => componentEntry m (strainSlot n) (radialFaceRow n) (heightFaceRow n)
      (n.val * (azimuthOrder : ℤ)) C d d'
    complexAdd
      (scaled energyFloor (complexFinSum 3 fun a => complexFinSum 3 fun b => part (unitMap a b)))
      (scaled vorticityFloor (complexFinSum 3 fun i => part (curlMap i)))

end AlpogeBuckmaster.Translation.EnergyLeaf
