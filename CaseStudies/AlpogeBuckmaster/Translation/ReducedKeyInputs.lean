import Certificate.ReducedKeyJet
import Translation.ReducedJetSources
import Translation.MemberFirstJet

namespace AlpogeBuckmaster.Translation.ReducedJet
open NumericalCertificates RealNode Breakdown.CertCell.GivenShape
open ProfileKey (C0 Layout Prepared block)
open private constant from Certificate.ReducedJet
open private number toComplex chartOperand from Certificate.ReducedKeyJet
open private jetInputs radialSize polarSize from Certificate.ProfileKey
noncomputable section

def scalarEntry (x : Tuple Tensor [C0]) : ℂ :=
  x.get .here (fun j => Fin.elim0 j)

private theorem constant_eval (z : ℤ) (v : Tuple Tensor Γ) : scalarEntry ((number z).eval v) = (z : ℂ) := rfl

private theorem cast_eval (k : Slot Γ R0) (v : Tuple Tensor Γ) :
    scalarEntry ((toComplex k).eval v) = (v.get k (fun j => Fin.elim0 j) : ℂ) := by
  change (∑ p : Coord [], (v.get k p : ℂ)) = _
  have eq (p : Coord []) : p = fun j => Fin.elim0 j := funext fun j => Fin.elim0 j
  simp only [eq]
  simp [Coord]

def prepared (s : Layout) (w : Tensor (ProfileKey.Data s)) (t x : ℝ)
    (y : Tensor (Vec 3)) (r sq : ℝ) (q : Tensor (Vec s.parameters)) (σ : ℝ) : Tuple Tensor (Prepared s) :=
  .cons w (.cons (fun _ => t) (.cons (fun _ => x) (.cons y (.cons (fun _ => r)
    (.cons (fun _ => sq) (.cons q (.cons (fun _ => σ) .nil)))))))

/-- Each ordinary chart operand is either a coordinate, a certified moved
slope, or the exact mixed partial of one of the packed amplitude splines. -/
theorem chartOperand_eval (s : Layout) (w : Tensor (ProfileKey.Data s)) (t x : ℝ)
    (y : Tensor (Vec 3)) (r sq : ℝ) (q : Tensor (Vec s.parameters)) (σ : ℝ)
    (a : (JetSpline.mesh s.radialT s.radialX).witness)
    (b : (JetSpline.mesh s.polarT s.polarX).witness)
    (ha : a.val = block w (ProfileKey.radial s) _) (hb : b.val = block w (ProfileKey.polar s) _)
    (hr : t ∈ Set.Icc 0 1) (hx : x ∈ Set.Icc (-1) 1)
    (g : OriginProfile) (z : ℂ) (slope : SlopeInputs s) (value : ℕ → ℝ → ℝ)
    (smooth : SmoothChart (JetSpline.decode s.radialT s.radialX a.val)
      (JetSpline.decode s.polarT s.polarX b.val) g t x)
    (slopeMatch : (slope.eval (prepared s w t x y r sq q σ)) =
      .cons (fun _ => value 0 t) (.cons (fun _ => value 1 t) (.cons (fun _ => value 2 t) .nil)))
    (src : Source) (i j : ℕ) (horigin : src ≠ .origin) (haxis : src ≠ .axisCoefficient)
    (hSlope : src = .slope → j = 0 → i ≤ 2) :
    scalarEntry ((chartOperand s slope src i j).eval (prepared s w t x y r sq q σ)) =
      decodedInputs (JetSpline.decode s.radialT s.radialX a.val)
        (JetSpline.decode s.polarT s.polarX b.val) g z value t x src i j := by
  cases src with
  | primary =>
    let blockMap : TensorMap (Prepared s) [JetSpline.Data s.radialT s.radialX,R0,R0] :=
      jetInputs s (ProfileKey.radial s) (radialSize s)
    let part := JetSpline.interiorDerivative s.radialT s.radialX i j
    change scalarEntry ((blockMap.pipeMaps part).eval _) = _
    rw [TensorMap.pipeMaps_eval]
    let addCoords (v : Tensor (JetSpline.Data s.radialT s.radialX)) :
        Tuple Tensor [JetSpline.Data s.radialT s.radialX,R0,R0] :=
      .cons v (.cons (fun _ => t) (.cons (fun _ => x) .nil))
    have project : blockMap.eval (prepared s w t x y r sq q σ) = addCoords (block w (ProfileKey.radial s) _) := rfl
    have eq : blockMap.eval (prepared s w t x y r sq q σ) = addCoords a.val :=
      project.trans (congrArg addCoords ha.symm)
    rw [eq]
    exact JetSpline.interiorDerivative_eval _ _ i j a t x hr hx smooth.primary_t smooth.primary_x
  | secondary =>
    let blockMap : TensorMap (Prepared s) [JetSpline.Data s.polarT s.polarX,R0,R0] :=
      jetInputs s (ProfileKey.polar s) (polarSize s)
    let part := JetSpline.interiorDerivative s.polarT s.polarX i j
    change scalarEntry ((blockMap.pipeMaps part).eval _) = _
    rw [TensorMap.pipeMaps_eval]
    let addCoords (v : Tensor (JetSpline.Data s.polarT s.polarX)) :
        Tuple Tensor [JetSpline.Data s.polarT s.polarX,R0,R0] :=
      .cons v (.cons (fun _ => t) (.cons (fun _ => x) .nil))
    have project : blockMap.eval (prepared s w t x y r sq q σ) = addCoords (block w (ProfileKey.polar s) _) := rfl
    have eq : blockMap.eval (prepared s w t x y r sq q σ) = addCoords b.val :=
      project.trans (congrArg addCoords hb.symm)
    rw [eq]
    exact JetSpline.interiorDerivative_eval _ _ i j b t x hr hx smooth.secondary_t smooth.secondary_x
  | origin => contradiction
  | axisCoefficient => contradiction
  | radialCoordinate =>
    rcases i with _ | _ | i <;> cases j <;>
      simp only [chartOperand, decodedInputs, cast_eval, constant_eval, prepared, Tuple.get, Int.cast_zero, Int.cast_one]
  | heightCoordinate =>
    cases i <;> rcases j with _ | _ | j <;>
      simp only [chartOperand, decodedInputs, cast_eval, constant_eval, prepared, Tuple.get, Int.cast_zero, Int.cast_one]
  | slope =>
    cases j with
    | zero =>
      have h := hSlope rfl rfl
      interval_cases i <;>
        rw [chartOperand, TensorMap.pipeMaps_eval, slopeMatch, cast_eval] <;> rfl
    | succ j =>
      cases i <;> simp only [chartOperand, decodedInputs, constant_eval, Int.cast_zero]

end
end AlpogeBuckmaster.Translation.ReducedJet
