import Translation.CellLeafBoundsForms

namespace AlpogeBuckmaster.Translation.CellLeafBounds
open NumericalCertificates RealNode ComplexNode Breakdown Breakdown.CertCell
open Breakdown.CertCell.CellCalculus Breakdown.CellCert.CellAnalysis
noncomputable section

attribute [local irreducible] pairField metric sesq charge loss

abbrev zeroCoord : Coord [] := fun i => Fin.elim0 i

abbrev matrixInputs (T : LeafValues) (ι : ℤ × ℤ) (p : ℝ × ℝ) (C : ModeCoefficients)
    (S : Fin 3 → Fin 3 → ℂ) (V : Fin 3 → ℂ) (ε : ℝ) : Tuple Tensor MatrixArgs :=
  .cons (mat (T.localMatrix ι p)) (.cons (triple C.curl C.strain C.velocity)
    (.cons (triple (T.boxCurl ι) (T.boxStrain ι) (T.boxVelocity ι))
      (.cons (mat S) (.cons (vector V) (.cons (scalar ε) .nil)))))

abbrev pointwiseInputs (K : CellBox) (T : LeafValues) (ch : ModeCharges)
    (ι : ℤ × ℤ) (p : ℝ × ℝ) (S : Fin 3 → Fin 3 → ℂ) (V : Fin 3 → ℂ) (ε : ℝ) :
    Tuple Tensor PointwiseArgs :=
  .cons (mat (T.localMatrix ι p)) (.cons (triple (T.boxPairCurl ι) (T.boxPairStrain ι) (T.boxPairVelocity ι))
    (.cons (triple (T.curlAbsorb ι) (T.strainAbsorb ι) (T.velocityAbsorb ι))
      (.cons (charges (ch.curl ι p) (ch.product ι p) (ch.gradient ι p) (ch.length ι p))
        (.cons (scalar (CellScalars.rHat K p)) (.cons (mat S) (.cons (vector V) (.cons (scalar ε) .nil)))))))

private theorem matrixMargin_eval (a p b ε : ℝ) (o : Coord []) :
    (matrixMargin.eval (.cons (scalar a) (.cons (scalar p) (.cons (scalar b) (.cons (scalar ε) .nil))))).get .here o =
      p - b - a + ε := by
  change (∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [], (p-b-a+ε)) = _
  simp [Coord]

private theorem pointwiseMargin_eval (a b h w r ε : ℝ) (o : Coord []) :
    (pointwiseMargin.eval (.cons (scalar a) (.cons (scalar b) (.cons (scalar h) (.cons (scalar w)
      (.cons (scalar r) (.cons (scalar ε) .nil))))))).get .here o = r*(a-w-b)+h+ε := by
  change (∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [],
    (r*(a-w-b)+h+ε)) = _
  simp [Coord]

abbrev MatrixPartsArgs := [CVec 12,R0,R0,R0,CMat 12 12,Vec 3,Vec 3,R0]

private theorem matrixParts_eval (T : LeafValues) (ι : ℤ × ℤ) (p : ℝ × ℝ) (C : ModeCoefficients)
    (S : Fin 3 → Fin 3 → ℂ) (V : Fin 3 → ℂ) (ε : ℝ) :
    let t : Tuple Tensor MatrixPartsArgs :=
      .cons (vector (pairVec S V)) (.cons (scalar (curlSq S)) (.cons (scalar (sumSq S))
        (.cons (scalar (vecSq V)) (.cons (mat (T.localMatrix ι p))
          (.cons (triple C.curl C.strain C.velocity)
            (.cons (triple (T.boxCurl ι) (T.boxStrain ι) (T.boxVelocity ι)) (.cons (scalar ε) .nil)))))))
    matrixParts.eval t =
      .cons (scalar (sesqValue (T.localMatrix ι p) (pairVec S V))) (.cons (scalar (coefPairValue C S V))
        (.cons (scalar (T.boxPenalty ι S V)) (.cons (scalar ε) .nil))) := by
  intro t
  let A : Slot MatrixPartsArgs (CMat 12 12) := .next (.next (.next (.next .here)))
  let u : Slot MatrixPartsArgs (CVec 12) := .here
  let a := (sesq A u).eval t
  let t₁ := Tuple.cons a t
  let ctx_f := R0 :: MatrixPartsArgs
  let d_f : Slot ctx_f (Vec 3) := .next (.next (.next (.next (.next (.next .here)))))
  let c_f : Slot ctx_f R0 := .next (.next .here)
  let g_f : Slot ctx_f R0 := .next (.next (.next .here))
  let v_f : Slot ctx_f R0 := .next (.next (.next (.next .here)))
  let f := (charge d_f c_f g_f v_f).eval t₁
  let t₂ := Tuple.cons f t₁
  let ctx_b := R0 :: R0 :: MatrixPartsArgs
  let d_b : Slot ctx_b (Vec 3) := .next (.next (.next (.next (.next (.next (.next (.next .here)))))))
  let c_b : Slot ctx_b R0 := .next (.next (.next .here))
  let g_b : Slot ctx_b R0 := .next (.next (.next (.next .here)))
  let v_b : Slot ctx_b R0 := .next (.next (.next (.next (.next .here))))
  let b := (charge d_b c_b g_b v_b).eval t₂
  have ha : a = scalar (sesqValue (T.localMatrix ι p) (pairVec S V)) :=
    funext (sesq_eval A u t (T.localMatrix ι p) (pairVec S V) rfl rfl)
  have hf : f = scalar (coefPairValue C S V) :=
    funext (charge_eval d_f c_f g_f v_f t₁ C.curl C.strain C.velocity _ _ _ rfl rfl rfl rfl)
  have hb : b = scalar (T.boxPenalty ι S V) :=
    funext (charge_eval d_b c_b g_b v_b t₂ (T.boxCurl ι) (T.boxStrain ι) (T.boxVelocity ι) _ _ _ rfl rfl rfl rfl)
  change Tuple.cons a (.cons f (.cons b (.cons (scalar ε) .nil))) = _
  rw [ha,hf,hb]

/-- Exact matrix residual on a paper leaf and one tested vector pair. -/
theorem matrix_eval (T : LeafValues) (ι : ℤ × ℤ) (p : ℝ × ℝ) (C : ModeCoefficients)
    (S : Fin 3 → Fin 3 → ℂ) (V : Fin 3 → ℂ) (ε : ℝ) (o : Coord []) :
    (matrix.eval (matrixInputs T ι p C S V ε)).get .here o =
      coefPairValue C S V - T.boxPenalty ι S V - sesqValue (T.localMatrix ι p) (pairVec S V) + ε := by
  unfold matrix
  simp only [TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval]
  let x : Tuple Tensor [CMat 3 3,CVec 3] := .cons (mat S) (.cons (vector V) .nil)
  let y : Tuple Tensor [CMat 12 12,Vec 3,Vec 3,R0] :=
    .cons (mat (T.localMatrix ι p)) (.cons (triple C.curl C.strain C.velocity)
      (.cons (triple (T.boxCurl ι) (T.boxStrain ι) (T.boxVelocity ι)) (.cons (scalar ε) .nil)))
  change (matrixMargin.eval (matrixParts.eval
    ((pairField.eval x).append ((metric.eval x).append y)))).get .here o = _
  rw [show pairField.eval x = _ from pairField_eval S V,
    show metric.eval x = _ from metric_eval S V]
  exact (congrArg (fun out => (matrixMargin.eval out).get .here o)
    (matrixParts_eval T ι p C S V ε)).trans (matrixMargin_eval _ _ _ _ o)

abbrev PointwisePartsArgs := [CVec 12,R0,R0,R0,CMat 12 12,Vec 3,Vec 3,Vec 4,R0,R0]

private theorem pointwiseParts_eval (K : CellBox) (T : LeafValues) (ch : ModeCharges)
    (ι : ℤ × ℤ) (p : ℝ × ℝ) (S : Fin 3 → Fin 3 → ℂ) (V : Fin 3 → ℂ) (ε : ℝ) :
    let t : Tuple Tensor PointwisePartsArgs :=
      .cons (vector (pairVec S V)) (.cons (scalar (curlSq S)) (.cons (scalar (sumSq S))
        (.cons (scalar (vecSq V)) (.cons (mat (T.localMatrix ι p))
          (.cons (triple (T.boxPairCurl ι) (T.boxPairStrain ι) (T.boxPairVelocity ι))
            (.cons (triple (T.curlAbsorb ι) (T.strainAbsorb ι) (T.velocityAbsorb ι))
              (.cons (charges (ch.curl ι p) (ch.product ι p) (ch.gradient ι p) (ch.length ι p))
                (.cons (scalar (CellScalars.rHat K p)) (.cons (scalar ε) .nil)))))))))
    pointwiseParts.eval t =
      .cons (scalar (sesqValue (T.localMatrix ι p) (pairVec S V))) (.cons (scalar (T.boxPairPenalty ι S V))
        (.cons (scalar (T.absorbValue ι S V))
          (.cons (scalar (supremumLoss (ch.curl ι p) (ch.product ι p) (ch.gradient ι p) (ch.length ι p) S V))
            (.cons (scalar (CellScalars.rHat K p)) (.cons (scalar ε) .nil))))) := by
  intro t
  let A : Slot PointwisePartsArgs (CMat 12 12) := .next (.next (.next (.next .here)))
  let u : Slot PointwisePartsArgs (CVec 12) := .here
  let a := (sesq A u).eval t
  let t₁ := Tuple.cons a t
  let ctx_b := R0 :: PointwisePartsArgs
  let d_b : Slot ctx_b (Vec 3) := .next (.next (.next (.next (.next (.next .here)))))
  let c_b : Slot ctx_b R0 := .next (.next .here)
  let g_b : Slot ctx_b R0 := .next (.next (.next .here))
  let v_b : Slot ctx_b R0 := .next (.next (.next (.next .here)))
  let b := (charge d_b c_b g_b v_b).eval t₁
  let t₂ := Tuple.cons b t₁
  let ctx_h := R0 :: R0 :: PointwisePartsArgs
  let d_h : Slot ctx_h (Vec 3) := .next (.next (.next (.next (.next (.next (.next (.next .here)))))))
  let c_h : Slot ctx_h R0 := .next (.next (.next .here))
  let g_h : Slot ctx_h R0 := .next (.next (.next (.next .here)))
  let v_h : Slot ctx_h R0 := .next (.next (.next (.next (.next .here))))
  let h := (charge d_h c_h g_h v_h).eval t₂
  let t₃ := Tuple.cons h t₂
  let ch₃ : Slot (R0 :: R0 :: R0 :: PointwisePartsArgs) (Vec 4) :=
    .next (.next (.next (.next (.next (.next (.next (.next (.next (.next .here)))))))))
  let lam := (ShiftEnclosure.readAt ch₃ 0).eval t₃
  let t₄ := Tuple.cons lam t₃
  let prod := (ShiftEnclosure.readAt ch₃.next 1).eval t₄
  let t₅ := Tuple.cons prod t₄
  let grad := (ShiftEnclosure.readAt ch₃.next.next 2).eval t₅
  let t₆ := Tuple.cons grad t₅
  let len := (ShiftEnclosure.readAt ch₃.next.next.next 3).eval t₆
  let t₇ := Tuple.cons len t₆
  let tctx := R0 :: R0 :: R0 :: R0 :: R0 :: R0 :: R0 :: PointwisePartsArgs
  let c₇ : Slot tctx R0 := .next (.next (.next (.next (.next (.next (.next (.next .here)))))))
  let g₇ : Slot tctx R0 := .next (.next (.next (.next (.next (.next (.next (.next (.next .here))))))))
  let v₇ : Slot tctx R0 := .next (.next (.next (.next (.next (.next (.next (.next (.next (.next .here)))))))))
  let w := (loss c₇ g₇ v₇ (.next (.next (.next .here)))
    (.next (.next .here)) (.next .here) .here).eval t₇
  have ha : a = scalar (sesqValue (T.localMatrix ι p) (pairVec S V)) :=
    funext (sesq_eval A u t (T.localMatrix ι p) (pairVec S V) rfl rfl)
  have hb : b = scalar (T.boxPairPenalty ι S V) :=
    funext (charge_eval d_b c_b g_b v_b t₁ (T.boxPairCurl ι) (T.boxPairStrain ι) (T.boxPairVelocity ι) _ _ _ rfl rfl rfl rfl)
  have hh : h = scalar (T.absorbValue ι S V) :=
    funext (charge_eval d_h c_h g_h v_h t₂ (T.curlAbsorb ι) (T.strainAbsorb ι) (T.velocityAbsorb ι) _ _ _ rfl rfl rfl rfl)
  have hLam : lam = scalar (ch.curl ι p) := funext (ShiftEnclosure.readAt_eval ch₃ 0 t₃)
  have hprod : prod = scalar (ch.product ι p) := funext (ShiftEnclosure.readAt_eval ch₃.next 1 t₄)
  have hgrad : grad = scalar (ch.gradient ι p) := funext (ShiftEnclosure.readAt_eval ch₃.next.next 2 t₅)
  have hlen : len = scalar (ch.length ι p) := funext (ShiftEnclosure.readAt_eval ch₃.next.next.next 3 t₆)
  have hw : w = scalar (supremumLoss (ch.curl ι p) (ch.product ι p) (ch.gradient ι p) (ch.length ι p) S V) :=
    funext (loss_eval c₇ g₇ v₇ (.next (.next (.next .here))) (.next (.next .here)) (.next .here) .here
      t₇ _ _ _ _ _ _ _ rfl rfl rfl hLam hprod hgrad hlen)
  change Tuple.cons a (.cons b (.cons h (.cons w (.cons (scalar (CellScalars.rHat K p)) (.cons (scalar ε) .nil))))) = _
  rw [ha,hb,hh,hw]

/-- Exact pointwise residual on the same paper matrix and tested vector pair. -/
theorem pointwise_eval (K : CellBox) (T : LeafValues) (ch : ModeCharges) (ι : ℤ × ℤ) (p : ℝ × ℝ)
    (S : Fin 3 → Fin 3 → ℂ) (V : Fin 3 → ℂ) (ε : ℝ) (o : Coord []) :
    (pointwise.eval (pointwiseInputs K T ch ι p S V ε)).get .here o =
      CellScalars.rHat K p * (sesqValue (T.localMatrix ι p) (pairVec S V)
        - supremumLoss (ch.curl ι p) (ch.product ι p) (ch.gradient ι p) (ch.length ι p) S V
        - T.boxPairPenalty ι S V) + T.absorbValue ι S V + ε := by
  unfold pointwise
  simp only [TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval]
  let x : Tuple Tensor [CMat 3 3,CVec 3] := .cons (mat S) (.cons (vector V) .nil)
  let y : Tuple Tensor [CMat 12 12,Vec 3,Vec 3,Vec 4,R0,R0] :=
    .cons (mat (T.localMatrix ι p)) (.cons (triple (T.boxPairCurl ι) (T.boxPairStrain ι) (T.boxPairVelocity ι))
      (.cons (triple (T.curlAbsorb ι) (T.strainAbsorb ι) (T.velocityAbsorb ι))
        (.cons (charges (ch.curl ι p) (ch.product ι p) (ch.gradient ι p) (ch.length ι p))
          (.cons (scalar (CellScalars.rHat K p)) (.cons (scalar ε) .nil)))))
  change (pointwiseMargin.eval (pointwiseParts.eval
    ((pairField.eval x).append ((metric.eval x).append y)))).get .here o = _
  rw [show pairField.eval x = _ from pairField_eval S V,
    show metric.eval x = _ from metric_eval S V]
  exact (congrArg (fun out => (pointwiseMargin.eval out).get .here o)
    (pointwiseParts_eval K T ch ι p S V ε)).trans (pointwiseMargin_eval _ _ _ _ _ _ o)

theorem matrix_iff (T : LeafValues) (ι : ℤ × ℤ) (p : ℝ × ℝ) (C : ModeCoefficients)
    (S : Fin 3 → Fin 3 → ℂ) (V : Fin 3 → ℂ) :
    (∀ ε, 0 < ε → 0 < (matrix.eval (matrixInputs T ι p C S V ε)).get .here zeroCoord) ↔
      sesqValue (T.localMatrix ι p) (pairVec S V) ≤ coefPairValue C S V - T.boxPenalty ι S V := by
  simp_rw [matrix_eval]
  rw [← nonnegative_iff_positive_slack, sub_nonneg]

theorem pointwise_iff (K : CellBox) (T : LeafValues) (ch : ModeCharges) (ι : ℤ × ℤ) (p : ℝ × ℝ)
    (S : Fin 3 → Fin 3 → ℂ) (V : Fin 3 → ℂ) :
    (∀ ε, 0 < ε → 0 < (pointwise.eval (pointwiseInputs K T ch ι p S V ε)).get .here zeroCoord) ↔
      0 ≤ CellScalars.rHat K p * (sesqValue (T.localMatrix ι p) (pairVec S V)
        - supremumLoss (ch.curl ι p) (ch.product ι p) (ch.gradient ι p) (ch.length ι p) S V
        - T.boxPairPenalty ι S V) + T.absorbValue ι S V := by
  simp_rw [pointwise_eval]
  rw [← nonnegative_iff_positive_slack]

end
end AlpogeBuckmaster.Translation.CellLeafBounds
