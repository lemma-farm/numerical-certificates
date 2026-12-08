import Translation.RealRowGramProgram
import Translation.RealRowGramFubini
import Translation.RowDivergence

namespace AlpogeBuckmaster.Translation.RealRowGramProgram
open NumericalCertificates RowFamily

/-- The row-family evaluator gives the paper's analytic generator pairing. -/
theorem gram_eval (s : Layout n) (w : (RowFamily.certificate s).witness)
    (a b : Fin (rows s)) :
    ((gram s).eval (.cons w.val .nil)).get .here (pairCoord a b) =
      (decodeRows s w.val).fieldPairingMatrix (CellMesh.decodeBox (meshData s w.val))
        s.azimuthOrder a b := by
  have exactGram := RealRowGram.finiteGram_eq_fieldPairingMatrix (isRowValues_of_witness s w)
  exact (gram_eval_finite s w a b).trans (congrFun (congrFun exactGram a) b)

end AlpogeBuckmaster.Translation.RealRowGramProgram
