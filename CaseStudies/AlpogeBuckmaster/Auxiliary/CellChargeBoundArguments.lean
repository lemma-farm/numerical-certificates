import Certificate.CellChargeBound
import Translation.CellLeafQuery
import Auxiliary.FarFieldValues
import Auxiliary.FarFieldStrain

namespace AlpogeBuckmaster.Translation.CellChargeBound
open NumericalCertificates RealNode ComplexNode Breakdown Breakdown.CertCell
open Breakdown.CellCert.CellAnalysis (cylPoint)
open FarField (scalar scalarCoord vector complexVector planeInput singleton_eq)
open TensorMap (pipeMaps_eval pairMaps_eval)
noncomputable section

abbrev tests := FarField.tests

abbrev env (w : Tensor P) (ε : ℝ) (p : ℝ × ℝ) (σ θ : ℝ)
    (seed : Space) (v : Fin 3 → ℂ) (u : Space) : Tuple Tensor (Args P) :=
  .cons w (tests ε p σ θ seed v u)

def shiftTable (s : Layout P n) (w : Tensor P) : Tensor (ShiftEnclosure.Data s.shift) :=
  (s.reference.eval (.cons w .nil)).get .here

def chargeTable (c : TensorMap [P,R0,R0] [Vec 4]) (w : Tensor P) (p : ℝ × ℝ) :
    Tensor (Vec 4) := (c.eval (planeInput w p)).get .here

def chargeValue (c : TensorMap [P,R0,R0] [Vec 4]) (w : Tensor P) (p : ℝ × ℝ)
    (slot : Fin 4) : ℝ := chargeTable c w p (vecCoord slot)

def meanTable (s : Layout P n) (w : Tensor P) (p : ℝ × ℝ) : Tensor (CMat 3 3) :=
  (s.meanCoefficient.eval (planeInput w p)).get .here

def hessianTable (s : Layout P n) (w : Tensor P) (σ : ℝ) (y : Space) : Tensor DefectFields.H3 :=
  (s.hessian.eval (.cons w (.cons (scalar σ) (.cons (vector y) .nil)))).get .here

theorem query_eval (walls : TensorMap [P] [Vec 4]) (w : Tensor P) (ε : ℝ)
    (x z σ θ : ℝ) (seed : Space) (v : Fin 3 → ℂ) (u : Space) :
    (query walls).eval (env w ε (x,z) σ θ seed v u) =
      env w ε (CellLeafQuery.point (CellLeafQuery.decodeBox walls w) x z) σ θ seed v u := by
  simp only [query, pipeMaps_eval, pairMaps_eval]
  let t : Tuple Tensor [P,R0,R0,R0,Vec 3,CVec 3,Vec 3] :=
    .cons w (.cons (scalar ε) (.cons (scalar σ) (.cons (scalar θ)
      (.cons (vector seed) (.cons (complexVector v) (.cons (vector u) .nil))))))
  let p := CellLeafQuery.point (CellLeafQuery.decodeBox walls w) x z
  change (installPoint P).eval (t.append ((CellLeafQuery.query walls).eval
    (.cons w (CellLeafQuery.seeds x z)))) = env w ε p σ θ seed v u
  rw [CellLeafQuery.query_eval]
  rfl

private theorem plane_eval (w : Tensor P) (ε : ℝ) (p : ℝ × ℝ) (σ θ : ℝ)
    (seed : Space) (v : Fin 3 → ℂ) (u : Space) :
    (plane P).eval (env w ε p σ θ seed v u) = planeInput w p := rfl

private theorem rotatedPoint_eval (w : Tensor P) (ε : ℝ) (p : ℝ × ℝ) (σ θ : ℝ)
    (seed : Space) (v : Fin 3 → ℂ) (u : Space) :
    (rotatedPoint P).eval (env w ε p σ θ seed v u) = .cons (vector (cylPoint p.1 θ p.2)) .nil := by
  rw [rotatedPoint, pipeMaps_eval]
  exact FarField.cylindricalPoint_eval p.1 p.2 θ

theorem readCharge_eval (c : TensorMap [P,R0,R0] [Vec 4]) (w : Tensor P)
    (ε : ℝ) (p : ℝ × ℝ) (σ θ : ℝ) (seed : Space) (v : Fin 3 → ℂ) (u : Space) (j : Fin 4) :
    (readCharge c j.val).eval (env w ε p σ θ seed v u) = .cons (scalar (chargeValue c w p j)) .nil := by
  simp only [readCharge, pipeMaps_eval, plane_eval]
  rw [singleton_eq (c.eval _)]
  apply congrArg (fun f : Tensor R0 => (Tuple.cons f .nil : Tuple Tensor [R0]))
  funext o
  refine (ShiftEnclosure.readAt_eval (.here : Slot [Vec 4] _) j.val
    (.cons (chargeTable c w p) .nil) o).trans ?_
  change ShiftEnclosure.packedEntry (chargeTable c w p) 0 j.val = chargeTable c w p (vecCoord j)
  simp only [ShiftEnclosure.packedEntry, Nat.zero_add, dite_eq_left j.isLt]

theorem stepArg_eval (s : Layout P n) (w : Tensor P) (ε : ℝ) (p : ℝ × ℝ) (σ θ : ℝ)
    (seed : Space) (v : Fin 3 → ℂ) (u : Space) :
    (stepArg s).eval (env w ε p σ θ seed v u) =
      .cons (scalar (ShiftEnclosure.packedEntry (shiftTable s w) 0 (ShiftEnclosure.offStep s.shift))) .nil := by
  simp only [stepArg, pipeMaps_eval]
  change (FarField.readStep s.shift).eval (s.reference.eval (.cons w .nil)) = _
  rw [singleton_eq (s.reference.eval _)]
  apply congrArg (fun f : Tensor R0 => (Tuple.cons f .nil : Tuple Tensor [R0]))
  funext o
  exact ShiftEnclosure.readAt_eval _ _ _ _

theorem referenceArgs_eval (s : Layout P n) (c : TensorMap [P,R0,R0] [Vec 4])
    (w : Tensor P) (ε : ℝ) (p : ℝ × ℝ) (σ θ : ℝ) (seed : Space) (v : Fin 3 → ℂ) (u : Space) :
    (referenceArgs s c).eval (env w ε p σ θ seed v u) =
      FarFieldStrain.referenceInputs s.shift (shiftTable s w) (chargeValue c w p 0) ε σ
        (cylPoint p.1 θ p.2) seed := by
  simp only [referenceArgs, pipeMaps_eval, pairMaps_eval, rotatedPoint_eval]
  rw [show (readCharge c 0).eval (env w ε p σ θ seed v u) = _ from readCharge_eval c w ε p σ θ seed v u 0]
  change (s.reference.eval (.cons w .nil)).append _ = _
  rw [singleton_eq (s.reference.eval _)]
  rfl

theorem meanArgs_eval (s : Layout P n) (c : TensorMap [P,R0,R0] [Vec 4])
    (w : Tensor P) (ε : ℝ) (p : ℝ × ℝ) (σ θ : ℝ) (seed : Space) (v : Fin 3 → ℂ) (u : Space) :
    (meanArgs s c).eval (env w ε p σ θ seed v u) =
      .cons (meanTable s w p) (.cons (complexVector v)
        (.cons (scalar (chargeValue c w p 1)) (.cons (scalar ε) .nil))) := by
  simp only [meanArgs, pipeMaps_eval, pairMaps_eval, plane_eval]
  rw [show (readCharge c 1).eval (env w ε p σ θ seed v u) = _ from readCharge_eval c w ε p σ θ seed v u 1]
  rw [singleton_eq (s.meanCoefficient.eval _)]
  rfl

private theorem hessianArgs_eval (w : Tensor P) (ε : ℝ) (p : ℝ × ℝ) (σ θ : ℝ)
    (seed : Space) (v : Fin 3 → ℂ) (u : Space) :
    (hessianArgs P).eval (env w ε p σ θ seed v u) =
      .cons w (.cons (scalar σ) (.cons (vector (cylPoint p.1 θ p.2)) .nil)) := by
  rw [hessianArgs, pairMaps_eval, rotatedPoint_eval]
  rfl

theorem waveArgs_eval (s : Layout P n) (c : TensorMap [P,R0,R0] [Vec 4])
    (w : Tensor P) (ε : ℝ) (p : ℝ × ℝ) (σ θ : ℝ) (seed : Space) (v : Fin 3 → ℂ) (u : Space) :
    (waveArgs s c).eval (env w ε p σ θ seed v u) =
      .cons (hessianTable s w σ (cylPoint p.1 θ p.2)) (.cons (meanTable s w p)
        (.cons (scalar θ) (.cons (vector u)
          (.cons (scalar (chargeValue c w p 2)) (.cons (scalar ε) .nil))))) := by
  simp only [waveArgs, pipeMaps_eval, pairMaps_eval, hessianArgs_eval, plane_eval]
  rw [show (readCharge c 2).eval (env w ε p σ θ seed v u) = _ from readCharge_eval c w ε p σ θ seed v u 2]
  rw [singleton_eq (s.hessian.eval _), singleton_eq (s.meanCoefficient.eval _)]
  rfl

theorem curlSign_eval (a ε : ℝ) :
    curlSign.eval (.cons (scalar a) (.cons (scalar ε) .nil)) = .cons (scalar (a+ε)) .nil := by
  apply congrArg (fun f : Tensor R0 => (Tuple.cons f .nil : Tuple Tensor [R0]))
  funext o
  change (∑ _ : Coord [], ∑ _ : Coord [], (a+ε)) = _
  simp [Coord]

end
end AlpogeBuckmaster.Translation.CellChargeBound
