import Certificate.CertificateScalarsSecants
import Auxiliary.NontrivialityBlock
import Translation.CertificateScalarsCandidate

namespace AlpogeBuckmaster.Translation.CertificateScalarsSecants

open NumericalCertificates RealNode ComplexNode Breakdown
open RowActuators (Layout)
open ShapeCandidate (Tests)
open private dataMap pull from Certificate.AppendBlock
open private one baseArgs_eval pull_mem from Translation.AppendBlock
open private shiftInput_eval from Translation.CellConstants
noncomputable section

def baseData (w : Tensor (Data a)) : Tensor (CVec a) := AppendBlock.baseData 8 w

def bounds (w : Tensor (Data a)) : Tensor Nontriviality.Bounds := AppendBlock.blockData a w

def shapeData (s : Layout n) (view : TensorMap [CVec a] [ShapeCandidate.Data s])
    (w : Tensor (Data a)) : Tensor (ShapeCandidate.Data s) :=
  CertificateScalarsCandidate.shapeData s view (baseData w)

private def query (s : Layout n) (ε : ℝ) (z : Tensor (Vec s.rowShift.shift.chart.parameters))
    (σ : ℝ) (y h : Space) : Tuple Tensor (Tests s) :=
  .cons (fun _ => ε) (.cons (fun _ => 0) (.cons (fun _ => 0) (.cons (fun _ => 0)
    (.cons z (.cons (fun _ => σ) (.cons (ShiftEnclosure.vectorTensor y) (.cons (ShiftEnclosure.vectorTensor h) .nil)))))))

private theorem project_eval (s : Layout n) (view : TensorMap [CVec a] [ShapeCandidate.Data s])
    (w : Tensor (Data a)) (ε : ℝ) (z : Tensor (Vec s.rowShift.shift.chart.parameters)) (σ : ℝ) (y h : Space) :
    (project s view).eval (.cons w (query s ε z σ y h)) =
      Nontriviality.args s.rowShift.shift (bounds w) (CertificateScalars.shiftTable s (shapeData s view w))
        ε z σ y h := by
  let env := Tuple.cons w (query s ε z σ y h)
  have test : (testArgs s (Data a)).eval env =
      .cons (fun _ => ε) (.cons z (.cons (fun _ => σ) (.cons (ShiftEnclosure.vectorTensor y)
        (.cons (ShiftEnclosure.vectorTensor h) .nil)))) := rfl
  have shift : (((AppendBlock.prefixMap a 8).pipeMaps view).pipeMaps (ShapeCandidate.shiftInput s)).eval
      (.cons w .nil) = .cons (CertificateScalars.shiftTable s (shapeData s view w)) .nil := by
    rw [TensorMap.pipeMaps_eval, TensorMap.pipeMaps_eval, one ((AppendBlock.prefixMap a 8).eval _)]
    change (ShapeCandidate.shiftInput s).eval (view.eval (.cons (baseData w) .nil)) = _
    rw [one (view.eval _), shiftInput_eval]
    rfl
  have head : env.get .here = w := rfl
  change (project s view).eval env = _
  simp only [project, TensorMap.pairMaps_eval, TensorMap.pipeMaps_eval, dataMap, TensorMap.eval,
    selectTensors, head, test]
  simp only [TensorMap.pipeMaps_eval] at shift
  rw [one ((AppendBlock.suffixMap a 8).eval _), shift]
  rfl

attribute [local irreducible] Region.Mem

def baseWitness (s : Layout n) (view : TensorMap [CVec a] [ShapeCandidate.Data s])
    (base : Certificate (CVec a) (Tests s)) (w : (extend s view base).witness) : base.witness := by
  refine ⟨baseData w.val, fun x hp => ?_⟩
  have args := baseArgs_eval (a := a) (b := 8) w.val x
  have pass := w.property x ((pull_mem _ _ _ _ _ _ args).mpr hp)
  simp only [extend, Region.inter_mem] at pass
  exact (pull_mem _ _ _ _ _ _ args).mp pass.1

theorem passes (s : Layout n) (view : TensorMap [CVec a] [ShapeCandidate.Data s])
    (base : Certificate (CVec a) (Tests s)) (w : (extend s view base).witness)
    (admit : ∀ x : Tuple Tensor (Tests s), (∀ o : Coord [], 0 < x.get .here o) → base.premise.Mem (baseData w.val) x) :
    Nontriviality.Passes s.rowShift.shift (bounds w.val) (CertificateScalars.shiftTable s (shapeData s view w.val)) := by
  apply Nontriviality.passes_of_blockCheck _ _ _ (project s view) w.val
  intro ε hε z σ y h
  let x := query s ε z σ y h
  have args := baseArgs_eval (a := a) (b := 8) w.val x
  have hp := admit x (fun _ => hε)
  have pass := w.property x ((pull_mem _ _ _ _ _ _ args).mpr hp)
  simp only [extend, Region.inter_mem] at pass
  exact ⟨x, project_eval s view w.val ε z σ y h, pass.2⟩

end
end AlpogeBuckmaster.Translation.CertificateScalarsSecants
