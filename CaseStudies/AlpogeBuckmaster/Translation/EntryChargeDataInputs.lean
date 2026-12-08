import Translation.EntryChargeData
import Translation.EntryChargeDataReplay

namespace AlpogeBuckmaster.Translation.EntryChargeData
open NumericalCertificates RealNode
open Breakdown.CellCert.CellAnalysis (CellBox)
noncomputable section

/-- The packed charge vector evaluates to the paper's charges in their common class. -/
theorem Tables.modeFieldsAt_eval (d : Tables cells modes) (K : Fin cells) (B : CellBox) (ι : ℤ × ℤ)
    (corners : TensorMap [P] [CornerTable (modes+1)]) (walls : TensorMap [P] [R0,R0,R0,R0])
    (w : Tensor P) (p : ℝ × ℝ) (source : corners.eval (.cons w .nil) = .cons (d.corners K) .nil)
    (endpoints : walls.eval (.cons w .nil) = .cons (fun _ => B.r₁) (.cons (fun _ => B.r₂)
      (.cons (fun _ => B.z₁) (.cons (fun _ => B.z₂) .nil)))) :
    let ch := d.modeCharges K B
    (modeFieldsOnInput (classRow d.keys ι) corners walls).eval
      (.cons w (.cons (fun _ => p.1) (.cons (fun _ => p.2) .nil))) =
      .cons (fun o => ![ch.curl ι p, ch.product ι p, ch.gradient ι p, ch.length ι p] (o 0)) .nil :=
  modeFieldsOnInput_eval (classRow d.keys ι) corners walls w (d.corners K) B.r₁ B.r₂ B.z₁ B.z₂ p
    source endpoints

/-- The scalar length projection supplies the same value to the box replay. -/
theorem Tables.lengthAt_eval (d : Tables cells modes) (K : Fin cells) (B : CellBox) (ι : ℤ × ℤ)
    (corners : TensorMap [P] [CornerTable (modes+1)]) (walls : TensorMap [P] [R0,R0,R0,R0])
    (w : Tensor P) (p : ℝ × ℝ) (source : corners.eval (.cons w .nil) = .cons (d.corners K) .nil)
    (endpoints : walls.eval (.cons w .nil) = .cons (fun _ => B.r₁) (.cons (fun _ => B.r₂)
      (.cons (fun _ => B.z₁) (.cons (fun _ => B.z₂) .nil)))) :
    (fieldOnInput (classRow d.keys ι) 3 corners walls).eval
      (.cons w (.cons (fun _ => p.1) (.cons (fun _ => p.2) .nil))) =
      .cons (fun _ => (d.modeCharges K B).length ι p) .nil :=
  fieldOnInput_eval (classRow d.keys ι) 3 corners walls w (d.corners K) B.r₁ B.r₂ B.z₁ B.z₂ p
    source endpoints

end
end AlpogeBuckmaster.Translation.EntryChargeData
