import Certificate.InstanceDataModelEval
import Translation.InstanceDataModel
import Auxiliary.AdjointEnclosurePack

namespace AlpogeBuckmaster.Translation.InstanceModel
open NumericalCertificates RealNode ComplexNode CellPolynomials Breakdown.CertCell
open Breakdown.CellCert.CellAnalysis (CellBox)
open private oriented from Translation.RowValues
open private orbit representatives findBlock_spec from Translation.InstanceDataModel
open private evalBlock PolyTable orientCoeff evalCoefficients evaluateComponents from Certificate.InstanceDataModelEval
open private gate gate_fin selected from Auxiliary.AdjointEnclosurePack
open private lookup from NumericalCertificates.Real
open private one from Translation.AppendBlock
noncomputable section

def evalArgs (s : Layout n) (w : Tensor (Data s)) (B : CellBox) (r z up : ℝ)
    (u : ℂ) (σ : ℝ) : Tuple Tensor (EvalPrepared s) :=
  .cons w (.cons (fun _ => B.r₁) (.cons (fun _ => B.r₂) (.cons (fun _ => B.z₁)
    (.cons (fun _ => B.z₂) (.cons (fun _ => r) (.cons (fun _ => z)
      (.cons (fun _ => up) (.cons (fun _ => u) (.cons (fun _ => σ) .nil)))))))))

theorem evaluationLabels_toFinset (s : Layout n) (K : Fin n) (f : Field) :
    (evaluationLabels s K f).toFinset = labels s K f := by
  ext ι
  simp only [List.mem_toFinset, evaluationLabels, List.mem_dedup, List.mem_flatMap, List.mem_filter,
    decide_eq_true_eq, labels, Finset.mem_biUnion, representatives, List.mem_toFinset,
    List.mem_map, orbit, Finset.mem_insert, Finset.mem_singleton, reflectLabel, labelFlip, List.mem_cons,
    List.not_mem_nil, or_false]
  constructor
  · rintro ⟨b,hb,h⟩
    exact ⟨b.label, ⟨b,hb,rfl⟩,h⟩
  · rintro ⟨q,⟨b,hb,rfl⟩,h⟩
    exact ⟨b,hb,h⟩

private theorem sum_scalar {A : Type*} [AddCommMonoid A] (a : A) : (∑ _ : Coord [], a) = a := by
  simp [Coord]

private theorem sumThree {a b c : ℕ} (f : Coord [a,b,c] → ℂ) :
    (∑ u, f u) = ∑ i : Fin a, ∑ j : Fin b, ∑ k : Fin c, f (Fin.cases i (pairCoord j k)) := by
  let e : Fin a × Coord [b,c] ≃ Coord [a,b,c] :=
    { toFun := fun p => Fin.cases p.1 p.2
      invFun := fun u => ⟨u 0, fun j => u j.succ⟩
      left_inv := fun _ => rfl
      right_inv := fun u => by funext i; exact Fin.cases rfl (fun _ => rfl) i }
  rw [← e.sum_comp, Fintype.sum_prod_type]
  simp only [sumMatrix]
  rfl

private theorem orientCoeff_eval (label ι : Label) (raw : Expr V .complex)
    (env : ∀ {k}, V k → Scalar k) :
    (orientCoeff label ι raw).eval env = oriented label ι (raw.eval env) := by
  unfold orientCoeff oriented
  by_cases h : label=0
  · rw [ite_eq_left h,ite_eq_left h]; rfl
  · rw [ite_eq_right h,ite_eq_right h]
    by_cases e : ι=label
    · rw [ite_eq_left e,ite_eq_left e]
    · rw [ite_eq_right e,ite_eq_right e]; rfl

private theorem evalCoefficients_eval (w : Tensor (CVec N)) (c d offset : ℕ) (label ι : Label)
    (j : Coord [c,d+1,d+1]) (p : Fin N)
    (hp : p.val = offset+((j 0).val*(d+1)+(j 1).val)*(d+1)+(j 2).val) :
    ((evalCoefficients N c d offset label ι).eval (.cons w .nil)).get .here j =
      oriented label ι (w (vecCoord p)) := by
  change (∑ u : Coord [N],
    gate (u 0).val ((offset : ℤ)+((j 0).val*(d+1)+(j 1).val)*(d+1)+(j 2).val) *
      (orientCoeff label ι (.var (.entry .here))).eval (fun {k} v => lookup j (.cons u .nil) (.cons w .nil) v)) = _
  simp only [orientCoeff_eval, Expr.eval, lookup, Tuple.get]
  have addr : (p.val : ℤ) = (offset : ℤ)+((j 0).val*(d+1)+(j 1).val)*(d+1)+(j 2).val := by
    rw [hp]
    push_cast
    rfl
  rw [← addr]
  have read := selected (fun u => oriented label ι (w u)) 0 p
  simp only [zero_add] at read
  exact read


private theorem evaluateComponents_eval (C : Tensor (PolyTable c d)) (B : CellBox)
    (r z : ℝ) (a : Fin c) :
    ((evaluateComponents c d).eval (.cons C (.cons (fun _ => B.r₁) (.cons (fun _ => B.r₂)
      (.cons (fun _ => B.z₁) (.cons (fun _ => B.z₂) (.cons (fun _ => r) (.cons (fun _ => z) .nil)))))))).get
        .here (vecCoord a) =
    ∑ p : Fin (d+1), ∑ q : Fin (d+1), C (Fin.cases a (pairCoord p q)) *
      (B.refR r : ℂ)^p.val * (B.refZ z : ℂ)^q.val := by
  let u : ℝ := ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [], (2*r-B.r₁-B.r₂)/(B.r₂-B.r₁)
  let v : ℝ := ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [], (2*z-B.z₁-B.z₂)/(B.z₂-B.z₁)
  change (∑ j : Coord [c,d+1,d+1], ∑ _ : Coord [], ∑ _ : Coord [],
    C j * (↑(u ^ ((j 1).val : ℤ).toNat) : ℂ) * (↑(v ^ ((j 2).val : ℤ).toNat) : ℂ) *
      gate a.val (j 0).val) = _
  have hu : u = B.refR r := by simp [u,CellBox.refR,Coord]
  have hv : v = B.refZ z := by simp [v,CellBox.refZ,Coord]
  simp only [sum_scalar,hu,hv,Int.toNat_natCast]
  rw [sumThree]
  change (∑ i : Fin c, ∑ p : Fin (d+1), ∑ q : Fin (d+1),
    C (Fin.cases i (pairCoord p q)) * (↑(B.refR r^p.val) : ℂ) * (↑(B.refZ z^q.val) : ℂ) * gate a.val i.val) = _
  simp [gate_fin,mul_ite,Finset.sum_ite_irrel]

set_option maxHeartbeats 600000 in
/-- The selected signed polynomial is evaluated on the same box and finite
coefficient table as the paper decoder. -/
theorem localPoly_eval (s : Layout n) (K : Fin n) (f : Field) (ι : Label)
    (w : Tensor (Data s)) (B : CellBox) (r z up : ℝ) (unit : ℂ) (σ : ℝ)
    (a : Fin f.components) :
    ((localPoly s K f ι).eval (evalArgs s w B r z up unit σ)).get .here (vecCoord a) =
      (polynomial s w K f ι a.val).eval B (r,z) := by
  have same : evalBlock s K f ι = findBlock s K f ι := rfl
  rw [localPoly,same,polynomial]
  cases e : findBlock s K f ι with
  | none =>
    change 0 = CellPoly.zero.eval B (r,z)
    simp [CellPoly.zero,CellPoly.eval]
  | some i =>
    let b := block s i
    let d := b.degree
    let offset := blockOffset s i
    let C := (evalCoefficients (Data s).shape.head! f.components d offset b.label ι).eval (.cons w .nil)
    let data : TensorMap (EvalPrepared s) [Data s] :=
      tensorMap [q,_lo,_hi,_bot,_top,_r,_z,_up,_unit,_σ] => yieldTensors [q]
    let coords : TensorMap (EvalPrepared s) [R0,R0,R0,R0,R0,R0] :=
      tensorMap [_q,lo,hi,bot,top,rc,zc,_up,_unit,_σ] => yieldTensors [lo,hi,bot,top,rc,zc]
    let input := evalArgs s w B r z up unit σ
    change (((((data.pipeMaps (evalCoefficients (Data s).shape.head! f.components d offset b.label ι)).pairMaps
      coords).pipeMaps (evaluateComponents f.components d)).eval input).get .here (vecCoord a)) = _
    erw [TensorMap.pipeMaps_eval,TensorMap.pairMaps_eval,TensorMap.pipeMaps_eval]
    change ((evaluateComponents f.components d).eval
      (C.append (.cons (fun _ => B.r₁) (.cons (fun _ => B.r₂) (.cons (fun _ => B.z₁)
        (.cons (fun _ => B.z₂) (.cons (fun _ => r) (.cons (fun _ => z) .nil)))))))).get
          .here (vecCoord a) = _
    rw [one C]
    change ((evaluateComponents f.components d).eval (.cons (C.get .here)
      (.cons (fun _ => B.r₁) (.cons (fun _ => B.r₂) (.cons (fun _ => B.z₁)
        (.cons (fun _ => B.z₂) (.cons (fun _ => r) (.cons (fun _ => z) .nil)))))))).get
          .here (vecCoord a) = _
    rw [evaluateComponents_eval]
    have bf : b.field = f := (findBlock_spec s K f ι i e).2.1
    have hb : a.val < b.field.components := bf.symm ▸ a.isLt
    let j : Fin b.field.components := ⟨a.val,hb⟩
    have formula : blockPolynomial s w i ι a.val =
        ⟨d, fun p q => oriented b.label ι (w (vecCoord (coefficientAddress s i j p q)))⟩ := by
      unfold blockPolynomial
      rw [dif_pos hb]
    change _ = (blockPolynomial s w i ι a.val).eval B (r,z)
    rw [formula]
    unfold CellPoly.eval
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [show C.get .here (Fin.cases a (pairCoord p q)) = _ from
      evalCoefficients_eval w f.components d offset b.label ι _ (coefficientAddress s i j p q) rfl]

end
end AlpogeBuckmaster.Translation.InstanceModel
