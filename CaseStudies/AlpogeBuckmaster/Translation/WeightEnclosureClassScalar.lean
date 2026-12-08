import Translation.WeightEnclosureClass
import Translation.WeightEnclosureScalarEvaluation

namespace AlpogeBuckmaster.Translation.WeightEnclosure
open NumericalCertificates RealNode ComplexNode Breakdown

/-- Read the strain weight for the chosen harmonic class from the shared witness. -/
theorem convDMap_eval (s : Layout width c e m) (w : Tensor (CVec width)) (y : Space)
    (q : Label) :
    (convDMap s).eval (.cons w (.cons (fun u => y (u 0)) (.cons (classQueryLabel q) .nil))) =
      .cons (fun _ => ((decodeWeights s w).strainWeight ((decodeWeights s w).classOf q)).eval
        (decodeWeights s w).chart y) .nil := by
  unfold convDMap
  rw [selectClassMap_eval]
  exact chartScalarInput_eval s.length (s.strain (s.classOf q)) 0 w y (decodeWeights s w).chart rfl

end AlpogeBuckmaster.Translation.WeightEnclosure
