import Translation.TreeRowNative
import Translation.TreeRowNativeResidual
import Translation.TreeGaugeEndpointCodes

namespace AlpogeBuckmaster.Translation.TreeRowNative.Plan
open NumericalCertificates RealNode ComplexNode Breakdown.CertCell CellCalculus Assembly TreeCandidate.Program
open TreeCandidate
open CellCalculusRecord (FiniteLayout)
open private gateR gateR_eq from Auxiliary.TreeGaugeKernel
noncomputable section

variable {n k : ℕ} {Q : TensorTy} {shift : RowShift.Layout n}
variable {l : FiniteLayout Q shift k} {p : Static.Plan l} (z : TreeRowNative.Plan p)

private def port (j : ℕ) : Fin p.free × Option (Fin p.free) × Bool :=
  ((z.ports.find? (fun a => a.1 == j)).map Prod.snd).getD (z.portDefault,none,false)

private def prescribed (K : Fin n) :
    CellCalculusRecord.Native shift l.ports k K → Fin p.slaved ⊕ Fin p.free → (ℤ × ℤ) × ℤ
  | .inl (.inl _), .inl _ => ((0,0),0)
  | .inl (.inr d), .inr f =>
      let port := z.port (l.portKey K d)
      ((if f = port.1 then 1 else 0,
        if port.2.1 = some f then if port.2.2 then -1 else 1 else 0),1)
  | .inr (.inl i), .inl a => ((if a = z.kappa i then 1 else 0,0),1)
  | .inr (.inr i), .inr f => ((if f = z.zeta i then 1 else 0,0),1)
  | _, _ => ((0,0),1)

private def code (row : Fin l.embeddingCount) (col : Fin p.width) :=
  let a := l.embeddingRow.symm row
  z.prescribed a.1 a.2 (finSumFinEquiv.symm col)

private def embeddingView (tree : Values P p.Data) : Values P (CMat l.embeddingCount p.width) :=
  tree.pipeMaps (Packed.complexMatrix (Packed.fieldOffset 0 p.compiler.sharedFields 0))

private def residual (m n : ℕ) :
    TensorMap [CMat m n,⟨.int,[m,n]⟩,⟨.int,[m,n]⟩,⟨.int,[m,n]⟩,R0] [Mat m n] :=
  tensorMap [a,re,im,flags,ε] =>
    letTensor out : Mat m n := ∑ᵀ (i,j) over [a[i,j] as x,re[i,j] as r,im[i,j] as s,flags[i,j] as m,ε] =>
      ε - Expr.toReal m * ((x.re - Expr.toReal r)^2 + (x.im - Expr.toReal s)^2);
    yieldTensors [out]

private def sourceArgs (tree : Values P p.Data) :=
  collect (.cons (embeddingView tree)
    (.cons (tree.pipeMaps (Packed.intMatrix (fun i j => (z.code i j).1.1)))
      (.cons (tree.pipeMaps (Packed.intMatrix (fun i j => (z.code i j).1.2)))
        (.cons (tree.pipeMaps (Packed.intMatrix (fun i j => (z.code i j).2))) .nil))))

/-- Variable/slaved entries supply the row coefficients. All other entries
must match the port, multiplier or zero prescribed by the same row plan. -/
def embeddingRegion (tree : Values P p.Data) : Region P (Tests p.width) :=
  fromKernel (ss := [[l.embeddingCount,p.width]]) ((static (z.sourceArgs tree)).pairMaps slack)
    (residual l.embeddingCount p.width)

set_option maxHeartbeats 550000 in
private theorem residual_at (a : Tensor (CMat m n))
    (re im mask : Tensor ⟨.int,[m,n]⟩) (ε : ℝ) (i : Fin m) (j : Fin n) :
    ((residual m n).eval (.cons a (.cons re (.cons im (.cons mask (.cons (fun _ => ε) .nil)))))).get .here
      (pairCoord i j) =
    ε - (mask (pairCoord i j) : ℝ) * (((a (pairCoord i j)).re - re (pairCoord i j))^2 +
      ((a (pairCoord i j)).im - im (pairCoord i j))^2) := by
  change (∑ a' : Coord [m,n], ∑ re' : Coord [m,n], ∑ im' : Coord [m,n],
    ∑ mask' : Coord [m,n], ∑ _ : Coord [],
    (ε - (mask mask' : ℝ) * (((a a').re - re re')^2 + ((a a').im - im im')^2)) *
      gateR i (a' 0) * gateR j (a' 1) * gateR i (re' 0) * gateR j (re' 1) *
      gateR i (im' 0) * gateR j (im' 1) * gateR i (mask' 0) * gateR j (mask' 1)) = _
  simp_rw [sumMatrix]
  change (∑ ai : Fin m, ∑ aj : Fin n, ∑ ri : Fin m, ∑ rj : Fin n,
    ∑ ii : Fin m, ∑ ij : Fin n, ∑ mi : Fin m, ∑ mj : Fin n, ∑ _ : Coord [],
    (ε - (mask (pairCoord mi mj) : ℝ) * (((a (pairCoord ai aj)).re - re (pairCoord ri rj))^2 +
      ((a (pairCoord ai aj)).im - im (pairCoord ii ij))^2)) *
      gateR i ai * gateR j aj * gateR i ri * gateR j rj * gateR i ii * gateR j ij *
      gateR i mi * gateR j mj) = _
  simp [gateR_eq, mul_ite, Coord]

set_option maxHeartbeats 750000 in
private theorem packed_eq (tree : Values P p.Data) (v : Tensor P)
    (pass : ∀ ε > 0, (z.embeddingRegion tree).Mem v (tests (fun _ => 0) ε))
    (row : Fin l.embeddingCount) (col : Fin p.width) (mask : (z.code row col).2 = 1) :
    let h := (z.code row col).1
    read (embeddingView tree) v (pairCoord row col) = ⟨h.1,h.2⟩ := by
  let h := (z.code row col).1
  let a := read (embeddingView tree) v (pairCoord row col)
  change a = ⟨h.1,h.2⟩
  have proof (ε : ℝ) (positive : 0 < ε) : 0 < ε - ((a.re - h.1)^2 + (a.im - h.2)^2) := by
    have test := pass ε positive
    simp only [embeddingRegion, kernel_mem, TensorMap.pairMaps_eval, static_eval, sourceArgs,
      collect_cons_eval, collect_nil_eval, read_pipeMaps, TreeGaugePhysical.intMatrix_read, slack_eval] at test
    let re : Tensor ⟨.int,[l.embeddingCount,p.width]⟩ :=
      fun o => (z.code (o 0) (o 1)).1.1
    let im : Tensor ⟨.int,[l.embeddingCount,p.width]⟩ :=
      fun o => (z.code (o 0) (o 1)).1.2
    let flags : Tensor ⟨.int,[l.embeddingCount,p.width]⟩ :=
      fun o => (z.code (o 0) (o 1)).2
    have gap : 0 < ((residual l.embeddingCount p.width).eval
      (.cons (read (embeddingView tree) v) (.cons re (.cons im (.cons flags
        (.cons (fun _ => ε) .nil)))))).get .here (pairCoord row col) :=
      test.1 (pairCoord row col)
    rw [residual_at] at gap
    change 0 < ε - ((z.code row col).2 : ℝ) * ((a.re - h.1)^2 + (a.im - h.2)^2) at gap
    rwa [mask, Int.cast_one, one_mul] at gap
  have zero : (a.re - (h.1 : ℝ))^2 + (a.im - (h.2 : ℝ))^2 = 0 := by
    by_contra hz
    have positive : 0 < (a.re - (h.1 : ℝ))^2 + (a.im - (h.2 : ℝ))^2 :=
      lt_of_le_of_ne (add_nonneg (sq_nonneg _) (sq_nonneg _)) (fun h => hz h.symm)
    exact (lt_irrefl (0 : ℝ)) (by simpa only [sub_self] using proof _ positive)
  apply Complex.ext <;> nlinarith [sq_nonneg (a.re - (h.1 : ℝ)),
    sq_nonneg (a.im - (h.2 : ℝ))]

end
end AlpogeBuckmaster.Translation.TreeRowNative.Plan
