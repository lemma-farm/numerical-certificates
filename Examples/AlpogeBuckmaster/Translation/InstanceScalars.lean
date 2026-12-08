import Certificate.InstanceScalars
import Translation.InstanceDataReduction
import Translation.ReductionScalars

namespace AlpogeBuckmaster.Translation.InstanceScalars
open NumericalCertificates
open InstanceData.Reduction (Layout)
open private one from Translation.AppendBlock
open private root_premise from Translation.InstanceDataReduction
noncomputable section

def instanceWitness (s : Layout n width c e m) (w : (certificate s).witness) :
    (InstanceData.Reduction.certificate s).witness :=
  CertificateScalarsAssembly.baseWitness (shape s) (shapeInput s) _ w

def rootWitness (s : Layout n width c e m) (w : (certificate s).witness) :
    (ReductionAdjoint.certificate s.base).witness :=
  InstanceData.Reduction.rootWitness s (instanceWitness s w)

def rawShape (s : Layout n width c e m) (w : Tensor (Data s)) :=
  CertificateScalarsAssembly.shapeData (shape s) (shapeInput s) w

theorem shapeInput_eval (s : Layout n width c e m) (w : Tensor (InstanceData.Reduction.Data s)) :
    (shapeInput s).eval (.cons w .nil) =
      .cons (ReductionScalars.baseShape s.base (InstanceData.Reduction.root s w)) .nil := by
  rw [shapeInput, TensorMap.pipeMaps_eval, one ((InstanceData.ReductionView.reductionInput s.base s.model width).eval _)]
  exact ReductionScalars.shapeInput_eval s.base _

theorem shape_shared (s : Layout n width c e m) (w : (certificate s).witness) :
    (ReductionScalars.cellWitness s.base (rootWitness s w)).val = rawShape s w.val := by
  rw [ReductionScalars.cellWitness_value]
  have eq := congrArg (fun xs : Tuple Tensor [ShapeCandidate.Data (shape s)] => xs.get .here)
    (shapeInput_eval s (instanceWitness s w).val)
  exact eq.symm

attribute [local irreducible] Region.Mem InstanceData.Reduction.certificate

private theorem admits (s : Layout n width c e m) (v : Tensor (InstanceData.Reduction.Data s)) :
    CertificateScalarsAssembly.Admits (a := baseWidth s) (shape s) (InstanceData.Reduction.certificate s) v := by
  intro x hx
  exact root_premise s v x hx

def scalarWitness (s : Layout n width c e m) (w : (certificate s).witness) :
    (CertificateScalars.certificate (shape s)).witness :=
  CertificateScalarsAssembly.scalarWitness (a := baseWidth s) (shape s) (shapeInput s)
    (InstanceData.Reduction.certificate s) w (ReductionScalars.cellWitness s.base (rootWitness s w))
    (shape_shared s w) (admits s (instanceWitness s w).val)

end
end AlpogeBuckmaster.Translation.InstanceScalars
