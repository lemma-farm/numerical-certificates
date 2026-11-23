import Certificate.VelocityProduct
import Auxiliary.ComplexCoordinates
import Translation.FourierReferenceTensor
import Translation.VelocityProductCalculus

namespace AlpogeBuckmaster.Translation.VelocityProduct

open NumericalCertificates ProfileKey RealNode
open ComplexNode.CoordinateEvaluation
open private applyFrame applyPhase frameTerm phaseTerm frameProduct phaseProduct from Certificate.VelocityProduct
open private sumMaps_eval from Translation.FourierReferenceTensor
open private singleton_repr from Translation.OrbitEvaluationTensor
open private withVars restrictIndex from NumericalCertificates.DSL

noncomputable section

def phaseTensor (p : Jet ℂ) : Tuple Tensor PhaseJet :=
  .cons (fun _ => p.value) (.cons (fun _ => p.firstV) (.cons (fun _ => p.firstW)
    (.cons (fun _ => p.mixed) .nil)))

def frameTensor (F : Fin 3 → Fin 3 → Jet ℝ) : Tuple Tensor FrameJet :=
  .cons (fun u => (F (u 0) (u 1)).value) (.cons (fun u => (F (u 0) (u 1)).firstV)
    (.cons (fun u => (F (u 0) (u 1)).firstW) (.cons (fun u => (F (u 0) (u 1)).mixed) .nil)))

def vectorTensor (g : Fin 3 → Jet ℂ) : Tuple Tensor VectorJet :=
  .cons (fun u => (g (u 0)).value) (.cons (fun u => (g (u 0)).firstV)
    (.cons (fun u => (g (u 0)).firstW) (.cons (fun u => (g (u 0)).mixed) .nil)))

def readVector (v : Tuple Tensor VectorJet) (i : Fin 3) : Jet ℂ :=
  let j := vecCoord i
  ⟨v.get .here j, v.get (.next .here) j, v.get (.next (.next .here)) j,
    v.get (.next (.next (.next .here))) j⟩

private theorem applyFrame_eq (a : Tensor Frame) (b : Tensor C3) (i : Fin 3) :
    (applyFrame.eval (.cons a (.cons b .nil))).get .here (vecCoord i) =
      ∑ j : Fin 3, (a (pairCoord i j) : ℂ) * b (vecCoord j) := by
  change (∑ u : Coord [3,3], ∑ v : Coord [3], (a u : ℂ) * b v *
    (gate i (u 0) : ℂ) * (gate (u 1) (axis v) : ℂ)) = _
  simp_rw [sum_gate_vec, sumMatrix]
  change (∑ k : Fin 3, ∑ j : Fin 3, (a (pairCoord k j) : ℂ) * b (vecCoord j) *
    (gate i k : ℂ)) = _
  simp_rw [← Finset.sum_mul]
  exact sum_gate _ _

private theorem applyPhase_eq (p : Tensor C0) (b : Tensor C3) (i : Fin 3) :
    (applyPhase.eval (.cons p (.cons b .nil))).get .here (vecCoord i) =
      p (fun j => Fin.elim0 j) * b (vecCoord i) := by
  change (∑ c : Coord [], ∑ v : Coord [3], p c * b v * (gate i (axis v) : ℂ)) = _
  simp_rw [sum_gate_vec]
  have h (c : Coord []) : c = (fun k => Fin.elim0 k) := by
    funext k
    exact Fin.elim0 k
  simp_rw [h, sum_scalar]

private theorem frameTerm_eq (f : Slot T Frame) (u : Slot T C3) (env : Tuple Tensor T)
    (i : Fin 3) :
    ((frameTerm f u).eval env).get .here (vecCoord i) =
      ∑ j : Fin 3, (env.get f (pairCoord i j) : ℂ) * env.get u (vecCoord j) := by
  rw [frameTerm, TensorMap.pipeMaps_eval]
  exact applyFrame_eq _ _ _

private theorem phaseTerm_eq (p : Slot T C0) (u : Slot T C3) (env : Tuple Tensor T)
    (i : Fin 3) :
    ((phaseTerm p u).eval env).get .here (vecCoord i) =
      env.get p (fun j => Fin.elim0 j) * env.get u (vecCoord i) := by
  rw [phaseTerm, TensorMap.pipeMaps_eval]
  exact applyPhase_eq _ _ _

private theorem read_append (a av aw avw : Tuple Tensor [C3]) (i : Fin 3) :
    readVector (a.append (av.append (aw.append avw))) i =
      ⟨a.get .here (vecCoord i), av.get .here (vecCoord i),
        aw.get .here (vecCoord i), avw.get .here (vecCoord i)⟩ := by
  rw [singleton_repr a, singleton_repr av, singleton_repr aw, singleton_repr avw]
  rfl

private theorem vecCoord_zero (i : Fin 3) : vecCoord i 0 = i := rfl

private theorem pairCoord_zero (i j : Fin 3) : pairCoord i j 0 = i := rfl

private theorem pairCoord_one (i j : Fin 3) : pairCoord i j 1 = j := rfl

private theorem frameProduct_eq (F : Fin 3 → Fin 3 → Jet ℝ) (g : Fin 3 → Jet ℂ) (i : Fin 3) :
    readVector (frameProduct.eval ((frameTensor F).append (vectorTensor g))) i =
      Jet.sum Finset.univ (fun j => ((F i j).ofReal).mul (g j)) := by
  simp only [frameProduct, TensorMap.pairMaps_eval, read_append,
    sumMaps_eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, frameTerm_eq, add_zero,
    frameTensor, vectorTensor, Tuple.append, Tuple.get, Jet.sum, Jet.mul, Jet.ofReal,
    Finset.sum_add_distrib, vecCoord_zero, pairCoord_zero, pairCoord_one]
  congr 1
  abel

private theorem phaseProduct_eq (p : Jet ℂ) (g : Fin 3 → Jet ℂ) (i : Fin 3) :
    readVector (phaseProduct.eval ((phaseTensor p).append (vectorTensor g))) i = p.mul (g i) := by
  simp only [phaseProduct, TensorMap.pairMaps_eval, read_append, sumMaps_eval, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, phaseTerm_eq, add_zero, phaseTensor, vectorTensor,
    Tuple.append, Tuple.get, Jet.mul, vecCoord_zero]
  congr 1
  abel

private theorem vectorTensor_read (v : Tuple Tensor VectorJet) :
    vectorTensor (readVector v) = v := by
  cases v with
  | cons g tail =>
    cases tail with
    | cons gv tail =>
      cases tail with
      | cons gw tail =>
        cases tail with
        | cons gvw tail =>
          cases tail
          have η (a : Coord [3]) : vecCoord (a 0) = a := by
            funext j
            exact Fin.cases rfl (fun i => Fin.elim0 i) j
          simp only [vectorTensor, readVector, Tuple.get, η]

/-- The DSL performs the complex product rule on the frame contraction;
the matrix index is the physical output coordinate. -/
theorem product_eval (p : Jet ℂ) (F : Fin 3 → Fin 3 → Jet ℝ) (g : Fin 3 → Jet ℂ) (i : Fin 3) :
    readVector (product.eval ((phaseTensor p).append ((frameTensor F).append (vectorTensor g)))) i =
      p.mul (Jet.sum Finset.univ (fun j => ((F i j).ofReal).mul (g j))) := by
  rw [product, TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval, TensorMap.pipeMaps_eval]
  change readVector (phaseProduct.eval ((phaseTensor p).append
    (frameProduct.eval ((frameTensor F).append (vectorTensor g))))) i = _
  rw [← vectorTensor_read (frameProduct.eval ((frameTensor F).append (vectorTensor g))), phaseProduct_eq,
    frameProduct_eq]

end
end AlpogeBuckmaster.Translation.VelocityProduct
