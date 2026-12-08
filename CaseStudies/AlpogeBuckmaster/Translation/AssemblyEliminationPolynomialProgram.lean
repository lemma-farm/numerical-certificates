import Certificate.ComplexNode
import Translation.RowGram
import Auxiliary.RowGram

namespace AlpogeBuckmaster.Translation.AssemblyElimination
open NumericalCertificates RealNode ComplexNode CellPolynomials
open Breakdown.CertCell Breakdown.CellCert.CellAnalysis
open private gate collapse from Auxiliary.RowGram
noncomputable section

abbrev PolyTensor (d : ℕ) : TensorTy := ⟨.complex,[d+1,d+1]⟩

/-- A row-band coefficient is expressed in the reference rectangle coordinates. -/
def polynomialPair (d e : ℕ) : TensorMap [PolyTensor d,PolyTensor e,R0,R0,R0,R0] [C0] :=
  tensorMap [p,q,rlo,rhi,zlo,zhi] =>
    letTensor rad : Mat (d+e+1) (d+e+1) := radialMoments (d+e) rlo rhi;
    letTensor ver : Mat (d+e+1) (d+e+1) := verticalMoments (d+e) zlo zhi;
    letTensor pair : C0 := ∑ᵀ over [p[i,j] as a,q[k,l] as b,rad[i,k] as r,ver[j,l] as z] =>
      a * Expr.pair b.re (-b.im) * Expr.toComplex (r*z);
    yieldTensors [pair]

private def polynomial (a : Tensor (PolyTensor d)) : CellPoly :=
  ⟨d, fun i j => a (pairCoord i j)⟩

theorem polynomialPair_eval {d e : ℕ} (a : Tensor (PolyTensor d)) (b : Tensor (PolyTensor e))
    (box : CellBox) (o : Coord []) :
    ((polynomialPair d e).eval
      (.cons a (.cons b (.cons (fun _ => box.r₁) (.cons (fun _ => box.r₂)
        (.cons (fun _ => box.z₁) (.cons (fun _ => box.z₂) .nil))))))).get .here o =
      polynomialPairing box (polynomial a) (polynomial b) := by
  let r := (radialMoments (d+e) .here (.next .here)).eval (endpoints box.r₁ box.r₂)
  let z := (verticalMoments (d+e) .here (.next .here)).eval (endpoints box.z₁ box.z₂)
  let weight (u : Coord [d+1,d+1]) (v : Coord [e+1,e+1])
      (x y : Coord [d+e+1,d+e+1]) : ℂ :=
    a u * starRingEnd ℂ (b v) * ((r x * z y : ℝ) : ℂ)
  change (∑ u : Coord [d+1,d+1], ∑ v : Coord [e+1,e+1],
    ∑ x : Coord [d+e+1,d+e+1], ∑ y : Coord [d+e+1,d+e+1],
      weight u v x y * gate (u 0).val (x 0).val * gate (v 0).val (x 1).val *
        gate (u 1).val (y 0).val * gate (v 1).val (y 1).val) = _
  let left (i : Fin (d+1)) : Fin (d+e+1) := i.castLE (by omega)
  let right (i : Fin (e+1)) : Fin (d+e+1) := i.castLE (by omega)
  have ysum (u : Coord [d+1,d+1]) (v : Coord [e+1,e+1]) (x : Coord [d+e+1,d+e+1]) :=
    collapse (fun y => weight u v x y * gate (u 0).val (x 0).val * gate (v 0).val (x 1).val)
      (left (u 1)) (right (v 1))
  have xsum (u : Coord [d+1,d+1]) (v : Coord [e+1,e+1]) :=
    collapse (fun x => weight u v x (pairCoord (left (u 1)) (right (v 1))))
      (left (u 0)) (right (v 0))
  trans ∑ u : Coord [d+1,d+1], ∑ v : Coord [e+1,e+1],
      weight u v (pairCoord (left (u 0)) (right (v 0))) (pairCoord (left (u 1)) (right (v 1)))
  · apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro v _
    calc
      _ = ∑ x : Coord [d+e+1,d+e+1],
          weight u v x (pairCoord (left (u 1)) (right (v 1))) *
            gate (u 0).val (x 0).val * gate (v 0).val (x 1).val := by
        apply Finset.sum_congr rfl
        intro x _
        exact ysum u v x
      _ = _ := xsum u v
  · simp_rw [sumMatrix]
    unfold polynomialPairing
    simp only [Fintype.sum_prod_type]
    rfl

end
end AlpogeBuckmaster.Translation.AssemblyElimination
