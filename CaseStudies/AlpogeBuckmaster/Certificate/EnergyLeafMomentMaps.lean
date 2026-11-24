import Certificate.EnergyLeafScalarPrograms

namespace AlpogeBuckmaster.Translation.EnergyLeaf

open NumericalCertificates

/-- Physical monomial terms with coefficients read from the candidate. -/
abbrev MomentPolynomial (P : TensorTy) := List (ℕ × RealMap P)

namespace MomentPolynomial

def constant (a : RealMap P) : MomentPolynomial P := [(0,a)]
def monic (n : ℕ) : MomentPolynomial P := [(n,realLiteral 1)]

def mul (a b : MomentPolynomial P) : MomentPolynomial P :=
  a.flatMap fun x => b.map fun y => (x.1 + y.1, realMul x.2 y.2)

def neg (a : MomentPolynomial P) : MomentPolynomial P :=
  a.map fun x => (x.1,realNeg x.2)

def derivative (a : MomentPolynomial P) : MomentPolynomial P :=
  a.map fun x => (x.1 - 1,realMul (realLiteral x.1) x.2)

def value (a : MomentPolynomial P) (x : RealMap P) : RealMap P :=
  realSum (a.map fun t => realMul t.2 (realPow x t.1))

def moment (a : MomentPolynomial P) (lo hi : RealMap P) : RealMap P :=
  realSum (a.map fun t => realMul t.2
    (realDiv (realSub (realPow hi (t.1+1)) (realPow lo (t.1+1))) (realLiteral (t.1+1 : ℕ))))

def basis (source : TensorMap [P] [RealNode.Mat count count]) (j : Fin count) :
    MomentPolynomial P :=
  (List.finRange (j.val+1)).map fun i =>
    (i.val, source.pipeMaps (realEntry j (i.castLE (Nat.succ_le_of_lt j.isLt))))

end MomentPolynomial

structure MomentWalls (P : TensorTy) where
  rLo : RealMap P
  rHi : RealMap P
  zLo : RealMap P
  zHi : RealMap P

structure BasisPolynomialMaps (P : TensorTy) (Q q : ℕ) where
  radial : Fin (Q+1) → MomentPolynomial P
  height : Fin (Q+1) → MomentPolynomial P
  radialFace : Fin (q+1) → MomentPolynomial P
  heightFace : Fin (q+1) → MomentPolynomial P

def BasisPolynomialMaps.ofTables (radial height : TensorMap [P] [RealNode.Mat count count])
    (Q q : ℕ) (hQ : Q < count) (hq : q < count) : BasisPolynomialMaps P Q q where
  radial j := MomentPolynomial.basis radial (j.castLE (Nat.succ_le_of_lt hQ))
  height j := MomentPolynomial.basis height (j.castLE (Nat.succ_le_of_lt hQ))
  radialFace j := MomentPolynomial.basis radial (j.castLE (Nat.succ_le_of_lt hq))
  heightFace j := MomentPolynomial.basis height (j.castLE (Nat.succ_le_of_lt hq))

structure ComponentTestMomentMaps (P : TensorTy) (Q : ℕ) (A : Type) where
  pair : A → (Fin (Q + 1) × Fin (Q + 1)) → RealMap P
  gram : A → A → RealMap P

structure ComponentMomentMaps (P : TensorTy) (Q q : ℕ) where
  radialProj : (Fin (Q+1) × Fin (Q+1)) → (Fin (Q+1) × Fin (Q+1)) → RealMap P
  heightProj : (Fin (Q+1) × Fin (Q+1)) → (Fin (Q+1) × Fin (Q+1)) → RealMap P
  radialInner : ComponentTestMomentMaps P Q (Fin (Q-1) × Fin (Q+1))
  heightInner : ComponentTestMomentMaps P Q (Fin Q × Fin Q)
  radialOuter : ComponentTestMomentMaps P Q (Fin Q × Fin (q+1))
  heightOuter : ComponentTestMomentMaps P Q (Fin (q+1) × Fin (Q+1))
  angularAxis : ComponentTestMomentMaps P Q (Fin (Q+1) × Fin (Q+1))
  angularOff : ComponentTestMomentMaps P Q (Fin Q × Fin (Q+1))
  heightMoment : Fin (q+1) → Fin (q+1) → RealMap P
  radialMoment : Fin (q+1) → Fin (q+1) → RealMap P
  radialEndpoint : Fin 2 → Fin Q → RealMap P
  heightEndpoint : Fin 2 → Fin (Q+1) → RealMap P
  radiusInverse : RealMap P
  onAxis : RealMap P

private abbrev SeparableMap (P : TensorTy) := MomentPolynomial P × MomentPolynomial P

namespace SeparableMap

def mul (a b : SeparableMap P) : SeparableMap P :=
  (a.1.mul b.1,a.2.mul b.2)

def neg (a : SeparableMap P) : SeparableMap P := (a.1.neg,a.2)
def dr (a : SeparableMap P) : SeparableMap P := (a.1.derivative,a.2)
def dz (a : SeparableMap P) : SeparableMap P := (a.1,a.2.derivative)
def monic (j l : ℕ) : SeparableMap P := (MomentPolynomial.monic j,MomentPolynomial.monic l)

def moment (K : MomentWalls P) (a : SeparableMap P) : RealMap P :=
  realMul (a.1.moment K.rLo K.rHi) (a.2.moment K.zLo K.zHi)

end SeparableMap

open MomentPolynomial (constant monic)

def MomentWalls.axis (K : MomentWalls P) : RealMap P := realZeroFlag K.rLo

def MomentWalls.lineWeight (K : MomentWalls P) : MomentPolynomial P :=
  [(0,realSub (realLiteral 1) K.axis),(1,K.axis)]

def MomentWalls.innerRadius (K : MomentWalls P) : RealMap P :=
  realAdd K.axis (realMul (realSub (realLiteral 1) K.axis) K.rLo)

private def reference (lo hi : RealMap P) : MomentPolynomial P :=
  [(0,realDiv (realNeg (realAdd lo hi)) (realSub hi lo)),(1,realDiv (realLiteral 2) (realSub hi lo))]

private def oneSubSq (a : MomentPolynomial P) : MomentPolynomial P :=
  constant (realLiteral 1) ++ (a.mul a).neg

private def offPolynomial (K : MomentWalls P) : MomentPolynomial P :=
  [(0,realDiv K.rHi K.rHi),(1,realDiv (realLiteral (-1)) K.rHi)]

private def volume (B : BasisPolynomialMaps P Q q) (jl : Fin (Q+1) × Fin (Q+1)) : SeparableMap P :=
  (B.radial jl.1,B.height jl.2)

private def testMaps (K : MomentWalls P) (B : BasisPolynomialMaps P Q q) {A : Type}
    (pair : A → SeparableMap P) (gram : A → A → SeparableMap P) : ComponentTestMomentMaps P Q A where
  pair a jl := SeparableMap.moment K ((volume B jl).mul (pair a))
  gram a b := SeparableMap.moment K (gram a b)

private def weighted (W : SeparableMap P) (test : A → SeparableMap P) (a b : A) : SeparableMap P :=
  (W.mul (test a)).mul (test b)

/-- The projection, interior, boundary, and angular quadratures use
physical monomial arithmetic and the shared box and basis projections. -/
def finiteComponentMomentMaps (K : MomentWalls P) (B : BasisPolynomialMaps P Q q) :
    ComponentMomentMaps P Q q :=
  let refR := reference K.rLo K.rHi
  let refZ := reference K.zLo K.zHi
  let one := monic (P := P) 0
  let X := monic (P := P) 1
  let edge := X ++ constant (realNeg K.rLo)
  let rW : SeparableMap P := (X,one)
  let rProj : SeparableMap P := (K.lineWeight.mul (oneSubSq refR),one)
  let zProj : SeparableMap P := (K.lineWeight,oneSubSq refZ)
  let rInner : SeparableMap P := (edge.mul (oneSubSq refR),one)
  let zInner : SeparableMap P := (edge,oneSubSq refZ)
  let rOuter : SeparableMap P := (X.mul refR,one)
  let zOuter : SeparableMap P := (X,refZ)
  let off : SeparableMap P := (offPolynomial K,one)
  { radialProj := fun a b =>
      realMul K.innerRadius (SeparableMap.moment K ((rProj.mul (volume B a).dr).mul (volume B b).dr))
    heightProj := fun a b =>
      realMul K.innerRadius (SeparableMap.moment K ((zProj.mul (volume B a).dz).mul (volume B b).dz))
    radialInner :=
      let test (jl : Fin (Q-1) × Fin (Q+1)) := SeparableMap.monic (P := P) jl.1 jl.2
      testMaps K B (fun jl => (rInner.mul (test jl)).dr.neg) (weighted rInner test)
    heightInner :=
      let test (jl : Fin Q × Fin Q) := SeparableMap.monic (P := P) jl.1 jl.2
      testMaps K B (fun jl => (zInner.mul (test jl)).dz.neg) (weighted zInner test)
    radialOuter :=
      let test (jl : Fin Q × Fin (q+1)) := SeparableMap.mul (K.lineWeight,one)
        (SeparableMap.monic jl.1 jl.2)
      testMaps K B (fun jl => (rOuter.mul (test jl)).dr.neg) (weighted rW test)
    heightOuter :=
      let test (jl : Fin (q+1) × Fin (Q+1)) := SeparableMap.monic (P := P) jl.1 jl.2
      testMaps K B (fun jl => (zOuter.mul (test jl)).dz.neg) (weighted rW test)
    angularAxis :=
      let test (jl : Fin (Q+1) × Fin (Q+1)) := rW.mul (SeparableMap.monic jl.1 jl.2)
      testMaps K B test (weighted rW test)
    angularOff :=
      let test (jl : Fin Q × Fin (Q+1)) := SeparableMap.monic (P := P) jl.1 jl.2
      testMaps K B (fun jl => off.mul (test jl)) (weighted (rW.mul off) test)
    heightMoment := fun l l' => ((monic l.val).mul (B.heightFace l')).moment K.zLo K.zHi
    radialMoment := fun j j' => ((K.lineWeight.mul (monic j.val)).mul (B.radialFace j')).moment K.rLo K.rHi
    radialEndpoint := fun e j =>
      let r := if e = 0 then K.rLo else K.rHi
      realMul (realMul r (K.lineWeight.value r)) (realPow r j.val)
    heightEndpoint := fun e l => realPow (if e = 0 then K.zLo else K.zHi) l.val
    radiusInverse := realDiv (realLiteral 1) K.rHi
    onAxis := K.axis }

end AlpogeBuckmaster.Translation.EnergyLeaf
