import Certificate.InstanceDataReduction
import Certificate.InstanceDataModelEval

namespace AlpogeBuckmaster.Translation.InstanceData.Reduction
open NumericalCertificates RealNode
open private dataMap from Certificate.AppendBlock

def polynomialInput (s : Layout n width c nE nM) :
    TensorMap [Data s] [InstanceModel.Data s.model] :=
  let m := ReductionView.modelLayout s.base s.model
  (ReductionView.modelLinkInput s.base s.model width).pipeMaps
    ((AppendBlock.prefixMap (ModelLink.modelWidth m) width).pipeMaps (ModelCandidate.modelInput m))

def wallInput (s : Layout n width c nE nM) : TensorMap [Data s] [CellMesh.Data n] :=
  (potentialInput s).pipeMaps (LinkedPotentials.walls s.base.base)

def modelEvalArgs (s : Layout n width c nE nM) :
    TensorMap [Data s,R0,Vec 3] (InstanceModel.EvalInputs s.model) :=
  (dataMap (polynomialInput s) [R0,Vec 3]).pairMaps
    ((dataMap (wallInput s) [R0,Vec 3]).pairMaps
      (.ret (.cons (.next .here) (.cons (.next (.next .here)) .nil))))

/-- Evaluate the selected cell's model directly from the cumulative
reduction tensor and the physical time and point. -/
def modelEvaluate (s : Layout n width c nE nM) (K : Fin n) :
    TensorMap [Data s,R0,Vec 3] [Vec 3,Vec 3,Mat 3 3,Mat 3 3] :=
  (modelEvalArgs s).pipeMaps (InstanceModel.cellEvaluate s.model K ProfileKey.azimuthOrder)

end AlpogeBuckmaster.Translation.InstanceData.Reduction
