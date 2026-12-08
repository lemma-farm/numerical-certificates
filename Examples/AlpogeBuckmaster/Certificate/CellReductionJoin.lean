import Certificate.AppendBlock
import Certificate.JetSelected

namespace AlpogeBuckmaster.Translation.CellReduction
open NumericalCertificates RealNode
open private dataMap pull from Certificate.AppendBlock
open private inputRefs liftRefs from NumericalCertificates.DSL

abbrev Tag : TensorTy := ⟨.int, []⟩
abbrev JointTests (T U : List TensorTy) := Tag :: (T ++ U)

private abbrev realTensors (shapes : List Shape) := shapes.map (fun s => (⟨.real, s⟩ : TensorTy))

private def firstSlot (U : List TensorTy) : Slot T t → Slot (T ++ U) t
  | .here => .here
  | .next i => .next (firstSlot U i)

private def lastSlot (T : List TensorTy) (i : Slot U t) : Slot (T ++ U) t :=
  match T with
  | [] => i
  | _ :: rest => .next (lastSlot rest i)

def firstArgs (T U : List TensorTy) (view : TensorMap [P] [A]) :
    TensorMap (P :: JointTests T U) (A :: T) :=
  (dataMap view _).pairMaps (.ret (TensorMap.renameRefs (fun i => .next (.next (firstSlot U i))) (inputRefs T)))

def lastArgs (T U : List TensorTy) (view : TensorMap [P] [A]) :
    TensorMap (P :: JointTests T U) (A :: U) :=
  (dataMap view _).pairMaps (.ret (TensorMap.renameRefs (fun i => .next (.next (lastSlot T i))) (inputRefs U)))

private def countBad (s : Shape) (input : Slot Γ ⟨.real, s⟩) : Step Γ R0 :=
  .sum (.cons input .nil) (JetSpline.nonnegativeSide (.neg (.var (.entry .here))))

private def addCounts : TensorMap [R0,R0] [R0] :=
  tensorMap [a,b] =>
    letTensor c : R0 := ∑ᵀ over [a,b] => a+b;
    yieldTensors [c]

private def badCount : (shapes : List Shape) → TensorMap (realTensors shapes) [R0]
  | [] => .bind (.sum (out := R0) .nil (.toReal (.integer 0))) (.ret (.cons .here .nil))
  | s :: rest =>
    let head : TensorMap (realTensors (s :: rest)) [R0] := .bind (countBad s .here) (.ret (.cons .here .nil))
    let tail : TensorMap (realTensors (s :: rest)) (realTensors rest) := .ret (liftRefs _ (inputRefs _))
    (head.pairMaps (tail.pipeMaps (badCount rest))).pipeMaps addCounts

private def dispatch : TensorMap [Tag,R0,R0] [R0] :=
  tensorMap [tag,a,b] =>
    letTensor count : R0 := ∑ᵀ over [tag,a,b] =>
      let left := Expr.toReal (.delta tag)
      left*a+(1-left)*b;
    letTensor pass : R0 := ∑ᵀ over [count] => 1 - Expr.div count count;
    yieldTensors [pass]

private def selectRegion (v1 : TensorMap [P] [A]) (v2 : TensorMap [P] [B])
    (a : Region A T) (b : Region B U) : Region P (JointTests T U) :=
  let tag : TensorMap (P :: JointTests T U) [Tag] := .ret (.cons (.next .here) .nil)
  let first := (firstArgs T U v1).pipeMaps (a.residuals.pipeMaps (badCount a.shapes))
  let last := (lastArgs T U v2).pipeMaps (b.residuals.pipeMaps (badCount b.shapes))
  ⟨[[]], (tag.pairMaps (first.pairMaps last)).pipeMaps dispatch⟩

/-- The integer query selects which original implication to test. Both
candidate views are fixed maps on the same tensor. -/
def join (v1 : TensorMap [P] [A]) (v2 : TensorMap [P] [B])
    (a : Certificate A T) (b : Certificate B U) : Certificate P (JointTests T U) :=
  ⟨selectRegion v1 v2 a.premise b.premise, selectRegion v1 v2 a.conclusion b.conclusion⟩

def identityView (P : TensorTy) : TensorMap [P] [P] := .ret (.cons .here .nil)

end AlpogeBuckmaster.Translation.CellReduction
