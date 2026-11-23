import Certificate.WeightEnclosure
import Batteries.Tactic.OpenPrivate

namespace AlpogeBuckmaster.Translation.InstanceDataWeightMirror

open NumericalCertificates RealNode ComplexNode Splines
open WeightEnclosure (ScalarBlock StepBlock scalarArgs stepArgs)
open private liftRefs inputRefs from NumericalCertificates.DSL

def squareDifference {V : Kind → Type} : {k : Kind} → Expr V k → Expr V k → Expr V .real
  | .int, x, y => Expr.toReal (x-y)^2
  | .real, x, y => (x-y)^2
  | .complex, x, y => (x.re-y.re)^2 + (x.im-y.im)^2

def sameIndex (t : TensorTy) (indices : List (Fin t.shape.length)) :
    Expr (Variable [] [t,t]) .real :=
  indices.foldr (fun i term =>
    indexEq (Expr.var (.inputAxis .here i)) (Expr.var (.inputAxis (.next .here) i)) * term) 1

def tensorMargin (t : TensorTy) : TensorMap [t,t,R0] [R0] :=
  tensorMap [a,b,ε] =>
    letTensor err : R0 :=
      .sum (.cons a (.cons b .nil))
        (squareDifference (Expr.var (.entry .here)) (Expr.var (.entry (.next .here))) *
          sameIndex t (List.finRange t.shape.length));
    letTensor margin : R0 := ∑ᵀ over [err,ε] => ε-err;
    yieldTensors [margin]

def head (t : TensorTy) (ts : List TensorTy) : TensorMap (t :: ts) [t] :=
  .ret (.cons .here .nil)

def tail (t : TensorTy) (ts : List TensorTy) : TensorMap (t :: ts) ts :=
  .ret (liftRefs t (inputRefs ts))

def equalityCheck {P t : TensorTy} (a b : TensorMap [P] [t]) : Region P [R0] :=
  let data : TensorMap [P,R0] [P] := .ret (.cons .here .nil)
  let ε : TensorMap [P,R0] [R0] := .ret (.cons (.next .here) .nil)
  ⟨[[]], (((data.pipeMaps (a.pairMaps b)).pairMaps ε).pipeMaps (tensorMargin t))⟩

def compareTables {P : TensorTy} :
    (ts : List TensorTy) → (a b : TensorMap [P] ts) → Region P [R0]
  | [], _, _ => ⟨[], .ret .nil⟩
  | t :: ts, a, b =>
    (equalityCheck (a.pipeMaps (head t ts)) (b.pipeMaps (head t ts))).inter
      (compareTables ts (a.pipeMaps (tail t ts)) (b.pipeMaps (tail t ts)))

abbrev ScalarTables (nt nu nl dt du dl : ℕ) :=
  [Vec (nt+1), Vec (nu+1), Vec (nl+1), Coeffs nt nu dt du, Coeffs nt nl dt dl]

def zeroArgs (P : TensorTy) : TensorMap [P] [P,R0] :=
  tensorMap [w] =>
    letTensor zero : R0 := ∑ᵀ over [] => 0;
    yieldTensors [w,zero]

def scalarTables (s : ScalarBlock width) : TensorMap [CVec width]
    (ScalarTables s.radial s.upper s.lower s.radialDegree s.upperDegree s.lowerDegree) :=
  (((zeroArgs _).pipeMaps (scalarArgs s)).pipeMaps (JoinedScalar.unpack s.radial s.upper s.lower
    s.radialDegree s.upperDegree s.lowerDegree)).pipeMaps
      (tensorMap [t,xu,xl,u,l,_ε] => yieldTensors [t,xu,xl,u,l])

def flippedScalarTables (s : ScalarBlock width) : TensorMap [CVec width]
    (ScalarTables s.radial s.lower s.upper s.radialDegree s.lowerDegree s.upperDegree) :=
  (((zeroArgs _).pipeMaps (scalarArgs s)).pipeMaps (JoinedScalar.unpack s.radial s.upper s.lower
    s.radialDegree s.upperDegree s.lowerDegree)).pipeMaps
      (tensorMap [t,xu,xl,u,l,_ε] => yieldTensors [t,xl,xu,l,u])

def stepTables (s : StepBlock width) : TensorMap [CVec width] s.Tables :=
  ((zeroArgs _).pipeMaps (stepArgs s)).pipeMaps (tensorMap [t,x,u,l,_ε] => yieldTensors [t,x,u,l])

def flippedStepTables (s : StepBlock width) : TensorMap [CVec width] s.Tables :=
  ((zeroArgs _).pipeMaps (stepArgs s)).pipeMaps (tensorMap [t,x,u,l,_ε] => yieldTensors [t,x,l,u])

def ScalarShape (a b : ScalarBlock width) : Prop :=
  a.radial = b.radial ∧ a.upper = b.lower ∧ a.lower = b.upper ∧
    a.radialDegree = b.radialDegree ∧ a.upperDegree = b.lowerDegree ∧ a.lowerDegree = b.upperDegree

instance (a b : ScalarBlock width) : Decidable (ScalarShape a b) := by unfold ScalarShape; infer_instance

def StepShape (a b : StepBlock width) : Prop :=
  a.radial = b.radial ∧ a.transverse = b.transverse ∧ a.decay = b.decay

instance (a b : StepBlock width) : Decidable (StepShape a b) := by unfold StepShape; infer_instance

def reject (P : TensorTy) : Region P [R0] :=
  ⟨[[]], tensorMap [_w,_ε] =>
    letTensor z : R0 := ∑ᵀ over [] => 0;
    yieldTensors [z]⟩

def alignedScalarCheck (a b : ScalarBlock width) (h : ScalarShape a b) : Region (CVec width) [R0] := by
  rcases a with ⟨nt,nu,nl,dt,du,dl,off,ha⟩
  rcases b with ⟨nt',nu',nl',dt',du',dl',off',hb⟩
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := h
  exact compareTables _ (scalarTables ⟨nt,nu,nl,dt,du,dl,off,ha⟩)
    (flippedScalarTables ⟨nt,nl,nu,dt,dl,du,off',hb⟩)

def alignedStepCheck (a b : StepBlock width) (h : StepShape a b) : Region (CVec width) [R0] := by
  rcases a with ⟨nt,nx,d,off,ha⟩
  rcases b with ⟨nt',nx',d',off',hb⟩
  obtain ⟨rfl,rfl,rfl⟩ := h
  exact compareTables _ (stepTables ⟨nt,nx,d,off,ha⟩) (flippedStepTables ⟨nt,nx,d,off',hb⟩)

/-- Check the radial knot vectors and the swapped half-mesh and polynomial tables. -/
def scalarCheck (a b : ScalarBlock width) : Region (CVec width) [R0] :=
  if h : ScalarShape a b then alignedScalarCheck a b h else reject _

/-- A step datum retains its mesh and decay and exchanges the two value tables. -/
def stepCheck (a b : StepBlock width) : Region (CVec width) [R0] :=
  if h : StepShape a b then alignedStepCheck a b h else reject _

end AlpogeBuckmaster.Translation.InstanceDataWeightMirror
