import Translation.WeightDerivativeShareStep
import Translation.WeightDerivativeAdmissibleSamples
import Translation.ModeCoverLabels

namespace AlpogeBuckmaster.Translation.WeightEnclosure
open NumericalCertificates RealNode ComplexNode Breakdown Breakdown.CertCell
open Breakdown.CellCert.GivenFields (ChartParams)
open Breakdown.CertCell.Instance
open ModeCoverLabels (outwardWeight)
open private sharePoint shareLabel positiveFlag labelGate memberFlag signedFlag outwardFlag
  signedMemberMap outwardMaskMap scalarProduct scalarSum sumShareMaps outwardTerm shareCombine sharePieceMap
  from Certificate.WeightDerivativeShare
open private outward_weighted from Translation.ModeCoverLabels
open private sumPositions lookup from NumericalCertificates.Real
open private withVars scalarSlot from NumericalCertificates.DSL
noncomputable section

/-- Two integer slots store the first and second entries of the harmonic label. -/
def shareLabelTensor (ι : Label) : Tensor (Flags 2) :=
  fun u => if (u 0).val = 0 then ι.1 else ι.2

private theorem labelGate_eval (a b : Expr V .int) (l : Label)
    (env : ∀ {k}, V k → Scalar k) :
    (labelGate a b l).eval env = if ((a.eval env,b.eval env) : Label) = l then (1 : ℝ) else 0 := by
  change (((if (a.eval env : ℤ)-l.1=0 then 1 else 0 : ℤ) : ℝ) *
    ((if (b.eval env : ℤ)-l.2=0 then 1 else 0 : ℤ) : ℝ)) = _
  by_cases aeq : a.eval env = l.1 <;> by_cases beq : b.eval env = l.2 <;>
    simp [Prod.ext_iff, sub_eq_zero, aeq, beq]

private theorem memberFlag_eval (a b : Expr V .int) (ls : List Label)
    (env : ∀ {k}, V k → Scalar k) :
    (memberFlag a b ls).eval env = if ((a.eval env,b.eval env) : Label) ∈ ls then (1 : ℝ) else 0 := by
  induction ls with
  | nil => simp [memberFlag]; rfl
  | cons l ls ih =>
    let v : Label := (a.eval env,b.eval env)
    change (labelGate a b l).eval env + (1-(labelGate a b l).eval env) *
      (memberFlag a b ls).eval env = _
    rw [labelGate_eval,ih]
    change (if v = l then (1 : ℝ) else 0) + (1-(if v = l then 1 else 0)) *
      (if v ∈ ls then 1 else 0) = _
    by_cases h : v = l <;> simp [List.mem_cons, h, v] at *

private theorem signedFlag_eval (ls : List Label) (a b : Expr V .int)
    (env : ∀ {k}, V k → Scalar k) :
    (signedFlag ls a b).eval env =
      ModeWeights.ind (PieceWeights.inPiece (↑ls.toFinset : Set Label) (a.eval env,b.eval env)) := by
  let v : Label := (a.eval env,b.eval env)
  change (memberFlag a b ls).eval env + (1-(memberFlag a b ls).eval env) *
    (memberFlag (-a) (-b) ls).eval env = _
  rw [memberFlag_eval,memberFlag_eval]
  change (if v ∈ ls then (1 : ℝ) else 0) + (1-(if v ∈ ls then 1 else 0)) *
    (if -v ∈ ls then 1 else 0) = _
  by_cases hp : v ∈ ls <;> by_cases hn : -v ∈ ls <;>
    simp [ModeWeights.ind,PieceWeights.inPiece,← show v = (a.eval env,b.eval env) from rfl,hp,hn]

private theorem outwardFlag_eval (ls : List Label) (β : Label) (a b : Expr V .int)
    (env : ∀ {k}, V k → Scalar k) :
    (outwardFlag ls β a b).eval env = (outwardWeight ls.toFinset (a.eval env,b.eval env) β : ℝ) := by
  let v : Label := (a.eval env,b.eval env)
  change (1-(memberFlag a b ls).eval env) *
      (memberFlag (a+.integer β.1) (b+.integer β.2) ls).eval env +
    (1-(memberFlag (-a) (-b) ls).eval env) *
      (memberFlag (-a+.integer β.1) (-b+.integer β.2) ls).eval env = _
  rw [memberFlag_eval,memberFlag_eval,memberFlag_eval,memberFlag_eval]
  change (1-(if v ∈ ls then (1 : ℝ) else 0)) * (if v+β ∈ ls then 1 else 0) +
    (1-(if -v ∈ ls then 1 else 0)) * (if -v+β ∈ ls then 1 else 0) =
      (outwardWeight ls.toFinset v β : ℝ)
  by_cases hp : v ∈ ls <;> by_cases hps : v+β ∈ ls <;>
    by_cases hn : -v ∈ ls <;> by_cases hns : -v+β ∈ ls <;>
    norm_num [outwardWeight,hp,hps,hn,hns]

private theorem label_select (F : ℤ → ℤ → ℝ) (ι : Label) :
    (∑ i : Coord [2], ∑ j : Coord [2],
      ((if ((i 0).val : ℤ)-0=0 then 1 else 0 : ℤ) : ℝ) *
      ((if ((j 0).val : ℤ)-1=0 then 1 else 0 : ℤ) : ℝ) *
      F (shareLabelTensor ι i) (shareLabelTensor ι j)) = F ι.1 ι.2 := by
  simp_rw [sumVector]
  simp [Fin.sum_univ_two,shareLabelTensor,vecCoord]

private theorem signedMemberMap_eval (ls : List Label) (ι : Label) :
    (signedMemberMap ls).eval (.cons (shareLabelTensor ι) .nil) =
      .cons (fun _ => ModeWeights.ind (PieceWeights.inPiece (↑ls.toFinset : Set Label) ι)) .nil := by
  apply congrArg (fun f : Tensor R0 => Tuple.cons f (.nil : Tuple Tensor []))
  funext a
  simp only [withVars,Step.eval,selectTensors,sumPositions,indexEq,Expr.eval,
    Expr.fromInteger,lookup,Tuple.get,signedFlag_eval]
  exact label_select (fun p q => ModeWeights.ind
    (PieceWeights.inPiece (↑ls.toFinset : Set Label) (p,q))) ι

private theorem outwardMaskMap_eval (ls : List Label) (ι β : Label) :
    (outwardMaskMap ls β).eval (.cons (shareLabelTensor ι) .nil) =
      .cons (fun _ => (outwardWeight ls.toFinset ι β : ℝ)) .nil := by
  apply congrArg (fun f : Tensor R0 => Tuple.cons f (.nil : Tuple Tensor []))
  funext a
  simp only [withVars,Step.eval,selectTensors,sumPositions,indexEq,Expr.eval,
    Expr.fromInteger,lookup,Tuple.get,outwardFlag_eval]
  exact label_select (fun p q => (outwardWeight ls.toFinset (p,q) β : ℝ)) ι

private theorem constantCoord (f : Tensor R0) (o : Coord []) :
    f = fun _ => f o := funext fun _ => congrArg f (funext fun i => Fin.elim0 i)

private def readScalar (xs : Tuple Tensor [R0]) : ℝ := xs.get .here (fun i => Fin.elim0 i)

private theorem scalar_output (xs : Tuple Tensor [R0]) :
    xs = .cons (fun _ => readScalar xs) .nil := by
  cases xs with | cons x xs =>
    cases xs
    exact congrArg (fun f : Tensor R0 => Tuple.cons f (.nil : Tuple Tensor [])) (constantCoord x _)

private theorem scalarProduct_eval (a b : ℝ) :
    scalarProduct.eval (.cons (fun _ => a) (.cons (fun _ => b) .nil)) =
      .cons (fun _ => a*b) .nil := by
  change Tuple.cons (F := Tensor) (a := R0) (fun _ => ∑ _ : Coord [], ∑ _ : Coord [], a*b) .nil = _
  simp [Coord]

private theorem scalarSum_eval (a b : ℝ) :
    scalarSum.eval (.cons (fun _ => a) (.cons (fun _ => b) .nil)) =
      .cons (fun _ => a+b) .nil := by
  apply congrArg (fun f : Tensor R0 => Tuple.cons f (.nil : Tuple Tensor []))
  funext o
  simp only [withVars,scalarSlot,Step.eval,selectTensors,sumPositions,Expr.eval,lookup,Tuple.get]
  simp [Coord]

private theorem sumShareMaps_eval (fs : List (TensorMap Γ [R0])) (env : Tuple Tensor Γ) :
    (sumShareMaps fs).eval env =
      .cons (fun _ => (fs.map fun f => readScalar (f.eval env)).sum) .nil := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    rw [sumShareMaps,TensorMap.pipeMaps_eval,TensorMap.pairMaps_eval,ih]
    rw [scalar_output (f.eval env)]
    exact scalarSum_eval _ _

private theorem positiveFlag_eval (a : Expr V .real) (env : ∀ {k}, V k → Scalar k) :
    (positiveFlag a).eval env = ModeWeights.ind (0 < a.eval env) := by
  let v := a.eval env
  change (Real.sqrt (v^2)+v)/(2*Real.sqrt (v^2)) = ModeWeights.ind (0 < v)
  rw [Real.sqrt_sq_eq_abs]
  rcases lt_trichotomy v 0 with h|h|h
  · simp [h.not_gt,ModeWeights.ind,abs_of_neg h]
  · simp [h,ModeWeights.ind]
  · simp [h,ModeWeights.ind,abs_of_pos h,← two_mul,h.ne']

private theorem div_eval (a b : Expr V .real) (env : ∀ {k}, V k → Scalar k) :
    (a/b).eval env = (a.eval env : ℝ)/b.eval env := rfl

private theorem shareCombine_eval (u g a b scale mask out : ℝ) :
    shareCombine.eval (.cons (fun _ => u) (.cons (fun _ => g) (.cons (fun _ => a)
      (.cons (fun _ => b) (.cons (fun _ => scale) (.cons (fun _ => mask)
        (.cons (fun _ => out) .nil))))))) =
      .cons (fun _ => a*mask*ModeWeights.ind (0 < u+g) + b*ModeWeights.ind (0 < u)*out/scale) .nil := by
  apply congrArg (fun f : Tensor R0 => Tuple.cons f (.nil : Tuple Tensor []))
  funext o
  simp only [withVars,scalarSlot,Step.eval,selectTensors,sumPositions,positiveFlag_eval,div_eval,
    Expr.eval,lookup,Tuple.get]
  simp [Coord]

private def shareEnv (w : Tensor (CVec width)) (y : Space) (ι : Label) :
    Tuple Tensor (ShareQuery width) :=
  .cons w (.cons (fun u => y (u 0)) (.cons (shareLabelTensor ι) .nil))

private theorem sharePoint_eval (w : Tensor (CVec width)) (y : Space) (ι : Label) :
    sharePoint.eval (shareEnv w y ι) = .cons w (.cons (fun u => y (u 0)) .nil) := rfl

private theorem shareLabel_eval (w : Tensor (CVec width)) (y : Space) (ι : Label) :
    shareLabel.eval (shareEnv w y ι) = .cons (shareLabelTensor ι) .nil := rfl

private theorem outwardTerm_eval (length : Fin width) (b : BoundLayout width e m)
    (pieces : List Label) (β ι : Label) (hβ : β ∈ b.labels)
    (w : Tensor (CVec width)) (y : Space) (P : ChartParams) (hL : P.L0 = (w (vecCoord length)).re) :
    readScalar ((outwardTerm length b pieces β).eval (shareEnv w y ι)) =
      (outwardWeight pieces.toFinset ι β : ℝ) * (decodeBoundValues b w P).bounds.ampW β y := by
  unfold outwardTerm
  cases h : b.harmonics.find? (fun row => row.label == β) with
  | none =>
    obtain ⟨row,hr,he⟩ := List.mem_map.mp (List.mem_toFinset.mp hβ)
    have no := List.find?_eq_none.mp h row hr
    simp [he] at no
  | some row =>
    rw [TensorMap.pipeMaps_eval,TensorMap.pairMaps_eval,TensorMap.pipeMaps_eval,
      TensorMap.pipeMaps_eval,sharePoint_eval,shareLabel_eval,chartBoundInput_eval length _ w y P hL,
      outwardMaskMap_eval]
    change readScalar (scalarProduct.eval
      (.cons (fun _ => (decodeChartBound row.velocity w).eval P y)
        (.cons (fun _ => (outwardWeight pieces.toFinset ι β : ℝ)) .nil))) = _
    rw [scalarProduct_eval]
    simp only [readScalar,Tuple.get,decodeBoundValues,ScalarShape.BoundValues.bounds,decodeAmplitude,
      h,Option.map_some,Option.getD_some]
    exact mul_comm ..

theorem packedOutwardMap_eval (length : Fin width) (b : BoundLayout width e m)
    (pieces : List Label) (w : Tensor (CVec width)) (y : Space) (P : ChartParams)
    (hL : P.L0 = (w (vecCoord length)).re) (ι : Label) :
    (packedOutwardMap length b pieces).eval
      (.cons w (.cons (fun u => y (u 0)) (.cons (shareLabelTensor ι) .nil))) =
      .cons (fun _ => PieceWeights.outward (decodeBoundValues b w P).bounds
        (↑pieces.toFinset : Set Label) (decodeBoundValues b w P).bounds.ampW ι y) .nil := by
  let B := (decodeBoundValues b w P).bounds
  let F (β : Label) := (outwardWeight pieces.toFinset ι β : ℝ) * B.ampW β y
  let labels := (b.harmonics.map HarmonicLayout.label).dedup
  change (sumShareMaps (labels.map (outwardTerm length b pieces))).eval (shareEnv w y ι) = _
  rw [sumShareMaps_eval,List.map_map]
  simp only [Function.comp_def]
  have same : (labels.map (fun β => readScalar
      ((outwardTerm length b pieces β).eval (shareEnv w y ι)))) = labels.map F := by
    apply List.map_congr_left
    intro β hβ
    have mem : β ∈ b.labels := by simpa [labels, BoundLayout.labels] using hβ
    exact outwardTerm_eval length b pieces β ι mem w y P hL
  have nodup : labels.Nodup := List.nodup_dedup _
  rw [same, ← List.sum_toFinset F nodup]
  change Tuple.cons (F := Tensor) (a := R0) (fun _ => ∑ β ∈ labels.toFinset, F β) .nil = _
  have support : labels.toFinset = B.harmonics := by
    ext β
    simp [labels,B,decodeBoundValues,ScalarShape.BoundValues.bounds,BoundLayout.labels]
  rw [support]
  exact congrArg (fun val : ℝ => Tuple.cons (F := Tensor) (a := R0) (fun _ => val) .nil)
    (outward_weighted B pieces.toFinset B.ampW ι y).symm

private theorem sharePieceMap_eval (length : Fin width) (a : EpsLayout width)
    (b : BoundLayout width e m) (gradient : TensorMap [CVec width,Vec 3] [R0])
    (w : Tensor (CVec width)) (y : Space) (P : ChartParams) (hL : P.L0 = (w (vecCoord length)).re)
    (ι : Label) (g : ℝ)
    (hv : (chartScalarInput length a.weight 1).eval (.cons w (.cons (fun u => y (u 0)) .nil)) =
      .cons (fun _ => (decodeScalar a.weight 1 w).eval P y) .nil)
    (hg : gradient.eval (.cons w (.cons (fun u => y (u 0)) .nil)) = .cons (fun _ => g) .nil) :
    let A := decodeEps a w
    let H := (decodeBoundValues b w P).bounds
    readScalar ((sharePieceMap length a b gradient).eval (shareEnv w y ι)) =
      A.share1.eval P y * ModeWeights.ind (PieceWeights.inPiece A.modes ι) *
        ModeWeights.ind (0 < A.weight.eval P y + g) +
      A.share2.eval P y * ModeWeights.ind (0 < A.weight.eval P y) *
        PieceWeights.outward H A.modes H.ampW ι y / A.scale.eval P y := by
  intro A H
  unfold sharePieceMap
  simp only [TensorMap.pipeMaps_eval,TensorMap.pairMaps_eval,sharePoint_eval,shareLabel_eval,
    hg,hv,chartStepInput_eval length _ w y P hL,
    signedMemberMap_eval]
  have out := packedOutwardMap_eval length b a.modeList w y P hL ι
  change (packedOutwardMap length b a.modeList).eval (shareEnv w y ι) = _ at out
  rw [out]
  let inputs : Tuple Tensor [R0,R0,R0,R0,R0,R0,R0] :=
    .cons (fun _ => A.weight.eval P y) (.cons (fun _ => g)
      (.cons (fun _ => A.share1.eval P y) (.cons (fun _ => A.share2.eval P y)
        (.cons (fun _ => A.scale.eval P y)
          (.cons (fun _ => ModeWeights.ind (PieceWeights.inPiece A.modes ι))
            (.cons (fun _ => PieceWeights.outward H A.modes H.ampW ι y) .nil))))))
  change readScalar (shareCombine.eval inputs) = _
  have combined := shareCombine_eval (A.weight.eval P y) g (A.share1.eval P y) (A.share2.eval P y)
    (A.scale.eval P y) (ModeWeights.ind (PieceWeights.inPiece A.modes ι))
    (PieceWeights.outward H A.modes H.ampW ι y)
  change shareCombine.eval inputs = _ at combined
  rw [combined]
  rfl

/-- Exact evaluation of the convection-share majorant from its scalar samples. -/
theorem packedShareMap_eval (s : Layout width c e m) (b : BoundLayout width e m)
    (gradient : Fin e → TensorMap [CVec width,Vec 3] [R0]) (w : Tensor (CVec width))
    (y : Space) (ι : Label)
    (hv : ∀ i, (chartScalarInput s.length (s.eps i).weight 1).eval
      (.cons w (.cons (fun u => y (u 0)) .nil)) =
      .cons (fun _ => (decodeScalar (s.eps i).weight 1 w).eval (decodeWeights s w).chart y) .nil)
    (hg : ∀ i, (gradient i).eval (.cons w (.cons (fun u => y (u 0)) .nil)) =
      .cons (fun _ => packedGradientBound (decodeWeights s w).chart (s.eps i).weight w 1 y) .nil) :
    (packedShareMap s b gradient).eval
      (.cons w (.cons (fun u => y (u 0)) (.cons (shareLabelTensor ι) .nil))) =
      .cons (fun _ => packedShareHat s w (decodeBoundValues b w (decodeWeights s w).chart).bounds ι y) .nil := by
  let P := (decodeWeights s w).chart
  let H := (decodeBoundValues b w P).bounds
  let F (i : Fin e) :=
    let a := (decodeWeights s w).eps i
    let v := a.weight.eval P y
    let g := packedGradientBound P (s.eps i).weight w 1 y
    a.share1.eval P y * ModeWeights.ind (PieceWeights.inPiece a.modes ι) *
      ModeWeights.ind (0 < v + g) +
      a.share2.eval P y * ModeWeights.ind (0 < v) *
      PieceWeights.outward H a.modes H.ampW ι y / a.scale.eval P y
  have len : P.L0 = (w (vecCoord s.length)).re := rfl
  change (packedShareMap s b gradient).eval (shareEnv w y ι) = _
  rw [packedShareMap,sumShareMaps_eval,List.map_map]
  simp only [Function.comp_def]
  have rows : ((List.finRange e).map (fun i =>
      readScalar ((sharePieceMap s.length (s.eps i) b (gradient i)).eval (shareEnv w y ι)))) =
      (List.finRange e).map F := by
    apply List.map_congr_left
    intro i _
    exact sharePieceMap_eval s.length (s.eps i) b (gradient i) w y P len ι _ (hv i) (hg i)
  rw [rows]
  change Tuple.cons (F := Tensor) (a := R0) (fun _ => ((List.finRange e).map F).sum) .nil = _
  rw [show ((List.finRange e).map F).sum = ∑ i, F i by
    simp only [List.finRange,List.map_ofFn,Function.comp_apply,List.sum_ofFn]]
  unfold packedShareHat
  simp only [packedSelectedCell_eval]
  rfl

end
end AlpogeBuckmaster.Translation.WeightEnclosure
