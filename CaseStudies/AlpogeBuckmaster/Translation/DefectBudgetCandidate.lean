import Certificate.DefectBudgetCandidate
import Translation.AppendBlock
import Translation.CertificateScalarsLocal
import Translation.CertificateScalarsOverlay

namespace AlpogeBuckmaster.Translation.DefectBudgetCandidate
open NumericalCertificates RealNode ComplexNode Breakdown Breakdown.CertCell
open private dataMap pull from Certificate.AppendBlock
open private baseArgs_eval blockArgs_eval one pull_mem from Translation.AppendBlock
open private shiftInput_eval from Translation.CellConstants
noncomputable section

def shapeData (s : RowActuators.Layout n) (view : TensorMap [CVec a] [ShapeCandidate.Data s])
    (w : Tensor (Data a)) : Tensor (ShapeCandidate.Data s) :=
  (view.eval (.cons (AppendBlock.baseData 2 w) .nil)).get .here

/-- The two checked bounds are uniform on the parameter domain. -/
def withBounds (w : Tensor (Data a)) (d : ExtendedCertificateData k) : ExtendedCertificateData k :=
  let caps := AppendBlock.blockData a w
  { d with defectBound := fun _ => caps (vecCoord 0)
           defectRowBound := fun _ => caps (vecCoord 1) }

theorem sharedShift_eval (s : RowActuators.Layout n) (view : TensorMap [CVec a] [ShapeCandidate.Data s])
    (w : Tensor (Data a)) :
    (shiftInput s view).eval (.cons w .nil) =
      .cons (CertificateScalars.shiftTable s (shapeData s view w)) .nil := by
  unfold shiftInput
  rw [TensorMap.pipeMaps_eval, TensorMap.pipeMaps_eval, one ((AppendBlock.prefixMap a 2).eval _)]
  rw [one (view.eval _)]
  exact shiftInput_eval s (shapeData s view w)

private theorem capRead_eval (caps : Tensor (Vec 2)) (i : Fin 2) (o : Coord []) :
    (ShiftEnclosure.readAt (.here : Slot [Vec 2] (Vec 2)) i.val).eval (.cons caps .nil) o =
      caps (vecCoord i) := by
  rw [ShiftEnclosure.readAt_eval, ShiftEnclosure.packedEntry, Nat.zero_add, dite_eq_left i.isLt]
  rfl

private theorem prepare_eval (s : RowActuators.Layout n) (w : Tensor (Data a))
    (u : Tensor (ShapeCandidate.Data s))
    (D : CellLayerData (arity s) C nE nM) (q : Fin (arity s) → ℝ) (ε : ℝ) :
    (prepare s).eval (.cons (AppendBlock.blockData a w)
      (.cons (fun _ => ε) (.cons (CertificateScalars.shiftTable s u) .nil))) =
      CertificateScalars.defectSizeArgsFor
        (withBounds w (CertificateScalars.installData s u D).cert) q 0 ε := by
  let t := s.rowShift.shift
  let table := CertificateScalars.shiftTable s u
  let caps := AppendBlock.blockData a w
  let slot : Slot [ShiftEnclosure.Data t] (ShiftEnclosure.Data t) := .here
  let cap (i : Fin 2) := (ShiftEnclosure.readAt (.here : Slot [Vec 2] (Vec 2)) i.val).eval (.cons caps .nil)
  let value (f : ScalarField) := (ShiftEnclosure.readAt slot f.column).eval (.cons table .nil)
  have hcap (i : Fin 2) : cap i = fun _ => caps (vecCoord i) := funext (capRead_eval caps i)
  have hval (f : ScalarField) : value f = fun _ => CertificateScalars.value s u f :=
    funext (ShiftEnclosure.readAt_eval slot _ _)
  change Tuple.cons (cap 0) (.cons (cap 1) (.cons (value .defectMax) (Tuple.cons (a := Vec (arity s)) (fun _ => (0 : ℝ))
    (.cons (value .coerciveL2) (.cons (value .coercivePin) (.cons (value .rowBound)
      (.cons (value .gapSize) (.cons (value .sizeBound) (Tuple.cons (a := R0) (fun _ => ε) .nil))))))))) = _
  simp only [hcap, hval]
  rfl

private theorem args_eval (s : RowActuators.Layout n) (view : TensorMap [CVec a] [ShapeCandidate.Data s])
    (w : Tensor (Data a)) (tail : Tuple Tensor ts)
    (D : CellLayerData (arity s) C nE nM) (q : Fin (arity s) → ℝ) (ε : ℝ) :
    (args s view ts).eval (.cons w (.cons (fun _ => ε) tail)) =
      CertificateScalars.defectSizeArgsFor
        (withBounds w (CertificateScalars.installData s (shapeData s view w) D).cert) q 0 ε := by
  simp only [args, TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval, dataMap, blockArgs_eval]
  change (prepare s).eval
    ((.cons (AppendBlock.blockData a w) (.cons (fun _ : Coord [] => ε) .nil) :
      Tuple Tensor [Vec 2, R0]).append ((shiftInput s view).eval (.cons w .nil))) = _
  rw [sharedShift_eval]
  exact prepare_eval s w (shapeData s view w) D q ε

def baseWitness (s : RowActuators.Layout n) (view : TensorMap [CVec a] [ShapeCandidate.Data s])
    (base : Certificate (CVec a) (R0 :: ts)) (w : (extend s view base).witness) :
    base.witness :=
  ⟨AppendBlock.baseData 2 w.val, fun xs hp => by
    have pass := w.property xs ((pull_mem _ _ _ _ _ _ (baseArgs_eval _ _)).mpr hp)
    exact (pull_mem _ _ _ _ _ _ (baseArgs_eval _ _)).mp ((Region.inter_mem _ _ _ _).mp pass).1⟩

/-- Every positive scalar slack is tested on the same data as the original
certificate. The zero target gap agrees with the installed profile targets. -/
theorem defectSizePass (s : RowActuators.Layout n) (view : TensorMap [CVec a] [ShapeCandidate.Data s])
    (base : Certificate (CVec a) (R0 :: ts)) (w : (extend s view base).witness)
    (D : CellLayerData (arity s) C nE nM)
    (admit : ∀ ε : ℝ, 0 < ε → ∃ xs : Tuple Tensor ts,
      base.premise.Mem (AppendBlock.baseData 2 w.val) (.cons (fun _ => ε) xs))
    (q : Fin (arity s) → ℝ) (ε : ℝ) (hε : 0 < ε) :
    let d := withBounds w.val (CertificateScalars.installData s (shapeData s view w.val) D).cert
    allPositive [[], [], [], []]
      ((CertificateScalars.defectSize (arity s)).eval (CertificateScalars.defectSizeArgsFor d q 0 ε)) := by
  obtain ⟨xs,hxs⟩ := admit ε hε
  have pass := w.property (.cons (fun _ => ε) xs)
    ((pull_mem _ _ _ _ _ _ (baseArgs_eval _ _)).mpr hxs)
  have budget : (budgetCheck s view ts).Mem w.val (.cons (fun _ => ε) xs) :=
    ((Region.inter_mem _ _ _ _).mp pass).2
  unfold budgetCheck Region.Mem at budget
  rw [TensorMap.pipeMaps_eval, args_eval s view w.val xs D q ε] at budget
  exact budget

end
end AlpogeBuckmaster.Translation.DefectBudgetCandidate
