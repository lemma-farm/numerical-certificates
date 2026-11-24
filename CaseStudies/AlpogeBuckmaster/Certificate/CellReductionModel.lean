import Certificate.CellBoxReplayErrors
import Certificate.InstanceDataModelEval
import Certificate.CellModelSplit
import Certificate.AdjointDefectSecantSamples
import Certificate.CellLeafQuery
import Certificate.JetSelected
import Certificate.AppendBlock

namespace AlpogeBuckmaster.Translation.CellReduction.Model
open NumericalCertificates RealNode DefectFields
open private dataMap from Certificate.AppendBlock

abbrev Tests := [R0,R0,V3,R0,V3]
abbrev Args (P : TensorTy) := P :: Tests
abbrev Values := [V3,J3,H3,V3,V3,J3,J3,Vec 5,V3,R0]

structure Layout (P : TensorTy) (n : ℕ) where
  model : InstanceModel.Layout n
  data : TensorMap [P] [InstanceModel.Data model]
  walls : TensorMap [P] [CellMesh.Data n]
  velocity : TensorMap [P,R0,V3] [V3]
  hessian : TensorMap [P,R0,V3] [H3]

def timePoint : TensorMap (Args P) [P,R0,V3] :=
  tensorMap [w,_ε,σ,y,_h,_u] => yieldTensors [w,σ,y]

def stepPoint : TensorMap (Args P) [P,R0,V3,R0] :=
  tensorMap [w,_ε,σ,y,h,_u] => yieldTensors [w,σ,y,h]

def modelArgs (s : Layout P n) : TensorMap (Args P) (InstanceModel.EvalInputs s.model) :=
  (dataMap s.data Tests).pairMaps ((dataMap s.walls Tests).pairMaps
    (tensorMap [_w,_ε,σ,y,_h,_u] => yieldTensors [σ,y]))

def marginsArgs (s : Layout P n) (K : Fin n) : TensorMap (Args P) Values :=
  let evaluated := (modelArgs s).pipeMaps (InstanceModel.cellEvaluate s.model K ProfileKey.azimuthOrder)
  let bounds := (dataMap s.data Tests).pipeMaps (CellBoxReplay.errorValues s.model K)
  let vectors : TensorMap (Args P) [V3,R0] := tensorMap [_w,ε,_σ,_y,_h,u] => yieldTensors [u,ε]
  (timePoint.pipeMaps s.velocity).pairMaps ((stepPoint.pipeMaps (AdjointDefectEnclosure.fieldSecants s.velocity)).pairMaps
    ((timePoint.pipeMaps s.hessian).pairMaps (evaluated.pairMaps (bounds.pairMaps vectors))))

private def bound (i : Fin 4) : TensorMap Values [R0] :=
  tensorMap [_F,_G,_H,_m₀,_m₁,_m₂,_m₃,b,_u,_ε] =>
    letTensor out : R0 := ShiftEnclosure.readAt b i.val;
    yieldTensors [out]

private def slack : TensorMap Values [R0] :=
  tensorMap [_F,_G,_H,_m₀,_m₁,_m₂,_m₃,_b,_u,ε] => yieldTensors [ε]

def velocityArgs : TensorMap Values [V3,V3,R0,R0] :=
  let sample : TensorMap Values [V3,V3] := tensorMap [F,_G,_H,m,_m₁,_m₂,_m₃,_b,_u,_ε] => yieldTensors [F,m]
  sample.pairMaps ((bound 0).pairMaps slack)

def vorticityArgs : TensorMap Values [J3,V3,R0,R0] :=
  let sample : TensorMap Values [J3,V3] := tensorMap [_F,G,_H,_m₀,m,_m₂,_m₃,_b,_u,_ε] => yieldTensors [G,m]
  sample.pairMaps ((bound 1).pairMaps slack)

def strainArgs : TensorMap Values [J3,J3,V3,R0,R0] :=
  let sample : TensorMap Values [J3,J3,V3] := tensorMap [_F,G,_H,_m₀,_m₁,m,_m₃,_b,u,_ε] => yieldTensors [G,m,u]
  sample.pairMaps ((bound 2).pairMaps slack)

def gradientArgs : TensorMap Values [H3,J3,V3,R0,R0] :=
  let sample : TensorMap Values [H3,J3,V3] := tensorMap [_F,_G,H,_m₀,_m₁,_m₂,m,_b,u,_ε] => yieldTensors [H,m,u]
  sample.pairMaps ((bound 3).pairMaps slack)

private def inBox (s : InstanceModel.Layout n) : TensorMap (InstanceModel.EvalPrepared s) [R0] :=
  tensorMap [_w,rlo,rhi,zlo,zhi,r,z,_up,_unit,_σ] =>
    letTensor flag : R0 := ∑ᵀ over [rlo,rhi,zlo,zhi,r,z] =>
      JetSpline.nonnegativeSide (Expr.sub r rlo) * JetSpline.nonnegativeSide (Expr.sub rhi r) *
        JetSpline.nonnegativeSide (Expr.sub z zlo) * JetSpline.nonnegativeSide (Expr.sub zhi z);
    yieldTensors [flag]

def boxFlag (s : Layout P n) (K : Fin n) : TensorMap (Args P) [R0] :=
  ((modelArgs s).pipeMaps (InstanceModel.prepareEval s.model K)).pipeMaps (inBox s.model)

private def radiusFlag (s : InstanceModel.Layout n) : TensorMap (InstanceModel.EvalPrepared s) [R0] :=
  tensorMap [_w,_rlo,_rhi,_zlo,_zhi,r,_z,_up,_unit,_σ] =>
    letTensor flag : R0 := ∑ᵀ over [r] =>
      Expr.sub (Expr.toReal (.integer 1)) (JetSpline.nonnegativeSide (Expr.neg r));
    yieldTensors [flag]

def positiveRadius (s : Layout P n) (K : Fin n) : TensorMap (Args P) [R0] :=
  ((modelArgs s).pipeMaps (InstanceModel.prepareEval s.model K)).pipeMaps (radiusFlag s.model)

private def multiplyFlag : TensorMap [R0,R0] [R0] :=
  tensorMap [a,b] =>
    letTensor c : R0 := ∑ᵀ over [a,b] => a*b;
    yieldTensors [c]

private def avoidFlag : TensorMap [R0,R0] [R0] :=
  tensorMap [a,b] =>
    letTensor c : R0 := ∑ᵀ over [a,b] => (1-a)*b;
    yieldTensors [c]

private def outside (s : Layout P n) : List (Fin n) → TensorMap (Args P) [R0]
  | [] => tensorMap [_w,_ε,_σ,_y,_h,_u] =>
    letTensor one : R0 := ∑ᵀ over [] => 1;
    yieldTensors [one]
  | K :: ks => ((boxFlag s K).pairMaps (outside s ks)).pipeMaps avoidFlag

def ownFlag (s : Layout P n) (K : Fin n) : TensorMap (Args P) [R0] :=
  ((((boxFlag s K).pairMaps (positiveRadius s K)).pipeMaps multiplyFlag).pairMaps
    (outside s ((List.finRange n).filter (· ≠ K)))).pipeMaps multiplyFlag

def testMargin (s : Layout P n) (K : Fin n) (raw : TensorMap Values [R0]) : Region P Tests :=
  let ε : TensorMap (Args P) [R0] := .ret (.cons (.next .here) .nil)
  ⟨[[]], (((ownFlag s K).pairMaps ((marginsArgs s K).pipeMaps raw)).pairMaps ε).pipeMaps CellLeafQuery.maskMargin⟩

def tests (s : Layout P n) (K : Fin n) : Region P Tests :=
  (testMargin s K (velocityArgs.pipeMaps CellModelSplit.vectorError)).inter
    ((testMargin s K (vorticityArgs.pipeMaps CellModelSplit.vorticityError)).inter
      ((testMargin s K (strainArgs.pipeMaps CellModelSplit.strainError)).inter
        (testMargin s K (gradientArgs.pipeMaps CellModelSplit.vortGradientError))))

def premise : Region P Tests :=
  ⟨[[],[],[]], tensorMap [_w,ε,_σ,_y,h,_u] =>
    letTensor gap : R0 := ∑ᵀ over [h] => 1-h;
    yieldTensors [ε,h,gap]⟩

/-- Every residual uses the common model and reference. Positive steps
approach zero while the tested point stays in the selected own solid. -/
def certificate (s : Layout P n) : Certificate P Tests :=
  ⟨premise, ((List.finRange n).map (tests s)).foldr Region.inter ⟨[], .ret .nil⟩⟩

end AlpogeBuckmaster.Translation.CellReduction.Model
