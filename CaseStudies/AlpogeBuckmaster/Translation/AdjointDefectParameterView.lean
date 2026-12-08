import Translation.AdjointDefectSecantView
import Translation.AdjointDefectNativeViews

namespace AlpogeBuckmaster.Translation.AdjointDefectEnclosure

open NumericalCertificates RealNode Breakdown
open ShiftEnclosure (vectorTensor)
noncomputable section

abbrev ParameterProjection (P : TensorTy) (k : ℕ) := TensorMap [P,Vec k] [Vec k]

/-- Projection fixes this coefficient vector using the same candidate as
the physical sample. -/
def FixesCoefficient (p : ParameterProjection P k) (w : Tensor P) (q : Fin k → ℝ) : Prop :=
  p.eval (.cons w (.cons (fun u => q (u 0)) .nil)) =
    .cons (fun u => q (u 0)) .nil

private def pointProjection (p : ParameterProjection P k) :
    TensorMap [P,Vec k,R0,Vec 3] [P,Vec k,R0,Vec 3] :=
  let data : TensorMap [P,Vec k,R0,Vec 3] [P] := tensorMap [w,_q,_σ,_y] => yieldTensors [w]
  let seed : TensorMap [P,Vec k,R0,Vec 3] [P,Vec k] := tensorMap [w,q,_σ,_y] => yieldTensors [w,q]
  let point : TensorMap [P,Vec k,R0,Vec 3] [R0,Vec 3] := tensorMap [_w,_q,σ,y] => yieldTensors [σ,y]
  (data.pairMaps (seed.pipeMaps p)).pairMaps point

private def secantProjectionQ (p : ParameterProjection P k) :
    TensorMap (ParameterSecantQuery P k) (ParameterSecantQuery P k) :=
  let point : TensorMap (ParameterSecantQuery P k) [P,Vec k,R0,Vec 3] :=
    tensorMap [w,q,σ,y,_h] => yieldTensors [w,q,σ,y]
  let step : TensorMap (ParameterSecantQuery P k) [R0] :=
    tensorMap [_w,_q,_σ,_y,h] => yieldTensors [h]
  (point.pipeMaps (pointProjection p)).pairMaps step

/-- Read the radial certificate on coefficient vectors projected onto the
closed parameter box and weighted ball. -/
def projectEnergy (p : ParameterProjection P k) (s : EnergyLayout P m k) : EnergyLayout P m k :=
  {s with sample := (pointProjection p).pipeMaps s.sample}

def projectSecant (p : ParameterProjection P k)
    (f : TensorMap (ParameterSecantQuery P k) [Vec 3]) :
    TensorMap (ParameterSecantQuery P k) [Vec 3] :=
  (secantProjectionQ p).pipeMaps f

private theorem pointProjection_eval (p : ParameterProjection P k)
    (w : Tensor P) (q : Fin k → ℝ) (σ : ℝ) (y : Space)
    (fixed : FixesCoefficient p w q) :
    (pointProjection p).eval (sampleArgs w q σ y) = sampleArgs w q σ y := by
  simp only [pointProjection, TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval]
  let a : Tuple Tensor [P,Vec k] := .cons w (.cons (fun u => q (u 0)) .nil)
  change ((.cons w .nil : Tuple Tensor [P]).append (p.eval a)).append
    (.cons (a := R0) (fun _ => σ) (.cons (vectorTensor y) .nil)) = _
  change p.eval a = _ at fixed
  rw [fixed]
  rfl

/-- Evaluate any point program at the projected coefficient vector. -/
def projectField (p : ParameterProjection P k) (f : TensorMap [P,Vec k,R0,Vec 3] ts) :
    TensorMap [P,Vec k,R0,Vec 3] ts :=
  (pointProjection p).pipeMaps f

theorem projectField_eval (p : ParameterProjection P k) (f : TensorMap [P,Vec k,R0,Vec 3] ts)
    (w : Tensor P) (q : Fin k → ℝ) (σ : ℝ) (y : Space)
    (fixed : FixesCoefficient p w q) :
    (projectField p f).eval (sampleArgs w q σ y) = f.eval (sampleArgs w q σ y) :=
  (TensorMap.pipeMaps_eval _ _ _).trans (congrArg f.eval (pointProjection_eval p w q σ y fixed))

theorem projectEnergy_eval (p : ParameterProjection P k) (s : EnergyLayout P m k)
    (w : Tensor P) (q : Fin k → ℝ) (σ : ℝ) (y : Space)
    (fixed : FixesCoefficient p w q) :
    (projectEnergy p s).sample.eval (sampleArgs w q σ y) = s.sample.eval (sampleArgs w q σ y) := by
  exact (TensorMap.pipeMaps_eval _ _ _).trans (congrArg s.sample.eval (pointProjection_eval p w q σ y fixed))

theorem sampleVector_projectEnergy (p : ParameterProjection P k) (s : EnergyLayout P m k)
    (w : Tensor P) (q : Fin k → ℝ) (σ : ℝ) (y : Space)
    (fixed : FixesCoefficient p w q) :
    sampleVector (projectEnergy p s) w q σ y = sampleVector s w q σ y := by
  simp only [sampleVector, projectEnergy_eval p s w q σ y fixed]

theorem projectSecant_eval (p : ParameterProjection P k)
    (f : TensorMap (ParameterSecantQuery P k) [Vec 3])
    (w : Tensor P) (q : Fin k → ℝ) (σ : ℝ) (y : Space) (h : ℝ)
    (fixed : FixesCoefficient p w q) :
    (projectSecant p f).eval (radialSecantArgs w q σ y h) = f.eval (radialSecantArgs w q σ y h) := by
  have input : (secantProjectionQ p).eval (radialSecantArgs w q σ y h) =
      radialSecantArgs w q σ y h := by
    simp only [secantProjectionQ, TensorMap.pairMaps_eval, TensorMap.pipeMaps_eval]
    change ((pointProjection p).eval (sampleArgs w q σ y)).append (.cons (a := R0) (fun _ => h) .nil) = _
    rw [pointProjection_eval p w q σ y fixed]
    rfl
  exact (TensorMap.pipeMaps_eval _ _ _).trans (congrArg f.eval input)

theorem radialSecantMargin_projectSecant (p : ParameterProjection P k) (s : EnergyLayout P m k)
    (f : TensorMap (ParameterSecantQuery P k) [Vec 3]) (w : Tensor P)
    (q : Fin k → ℝ) (σ : ℝ) (y : Space) (h ε : ℝ) (o : Coord [])
    (fixed : FixesCoefficient p w q) :
    ((radialSecantMargin s (projectSecant p f)).eval (radialSecantTestArgs w q σ y h ε)).get .here o =
      ((radialSecantMargin s f).eval (radialSecantTestArgs w q σ y h ε)).get .here o := by
  simp only [radialSecantMargin_eval, radialSecantSample, projectSecant_eval p f w q σ y h fixed]

end
end AlpogeBuckmaster.Translation.AdjointDefectEnclosure

namespace AlpogeBuckmaster.Translation.InstanceData.Reduction.Native

open NumericalCertificates RealNode Breakdown Breakdown.CellReduction.Instantiation AdjointDefectEnclosure
open ShiftEnclosure (packedEntry)
open private reductionPrefix shiftPrefix_read from Translation.AdjointDefectNativeViews
open private sectionVec section_repr flagAt radius_fits scale_fits from Auxiliary.ShiftDomain
open private one from Translation.AppendBlock
noncomputable section

set_option maxHeartbeats 1200000

private theorem shiftProject_eval (s : ShiftEnclosure.Layout) (w : Tensor (ShiftEnclosure.Data s))
    (q : Fin s.chart.parameters → ℝ) (i : Fin s.chart.parameters) :
    ((ShiftEnclosure.projectSeed s).eval (.cons w (.cons (fun u => q (u 0)) .nil))).get .here (vecCoord i) =
      Parameters.projection (ShiftEnclosure.adjoints s) (fun j => packedEntry w (ShiftEnclosure.offRadius s) j.val)
        (fun j => packedEntry w (ShiftEnclosure.offScale s) j.val) (packedEntry w 0 ScalarField.stiffRadius.column) q i := by
  rw [← Parameters.project_eval]
  rw [ShiftEnclosure.projectSeed, TensorMap.pipeMaps_eval]
  let env : Tuple Tensor [ShiftEnclosure.Data s,Vec s.chart.parameters] :=
    .cons w (.cons (fun u => q (u 0)) .nil)
  let bound := (ShiftEnclosure.readAt (.here : Slot [ShiftEnclosure.Data s,Vec s.chart.parameters] _)
    ScalarField.stiffRadius.column).eval env
  have hbound : bound = fun _ => packedEntry w 0 ScalarField.stiffRadius.column :=
    funext (ShiftEnclosure.readAt_eval _ _ env)
  have hflags : ShiftEnclosure.adjointFlags s = fun u => if u 0 ∈ ShiftEnclosure.adjoints s then 1 else 0 := by
    funext u
    have eta : u = vecCoord (u 0) := funext fun j => Fin.cases rfl (fun t => Fin.elim0 t) j
    exact (congrArg (ShiftEnclosure.adjointFlags s) eta).trans (flagAt s (u 0))
  have hargs : Tuple.cons (ShiftEnclosure.adjointFlags s) (.cons (sectionVec s w (ShiftEnclosure.offRadius s))
      (.cons (sectionVec s w (ShiftEnclosure.offScale s)) (.cons bound
        (.cons (fun u : Coord [s.chart.parameters] => q (u 0)) .nil)))) =
      Parameters.arguments (ShiftEnclosure.adjoints s) (fun j => packedEntry w (ShiftEnclosure.offRadius s) j.val)
        (fun j => packedEntry w (ShiftEnclosure.offScale s) j.val) (packedEntry w 0 ScalarField.stiffRadius.column) q := by
    rw [hbound,hflags,funext (section_repr s w _ (radius_fits s)),funext (section_repr s w _ (scale_fits s))]
    rfl
  exact congrArg (fun args => ((Parameters.project s.chart.parameters).eval args).get .here (vecCoord i)) hargs

private def parameterShift (s : Reduction.Layout n width c e m) (a : Sources s P) :
    TensorMap [P] [ShiftEnclosure.Data (rowLayout s).rowShift.shift] :=
  (reductionPrefix s a).pipeMaps
    ((OffsetEnclosure.shapePrefix s.base.base.base).pipeMaps (ShapeCandidate.shiftInput (rowLayout s)))

/-- The queried coefficient vector comes from the native shift table's own
projection. The same table supplies the decoded parameter domain. -/
def nativeDefectParam (s : Reduction.Layout n width c e m) (a : Sources s P) :
    ParameterProjection P (parameters s) :=
  let data : TensorMap [P,Vec (parameters s)] [P] := tensorMap [w,_q] => yieldTensors [w]
  let seed : TensorMap [P,Vec (parameters s)] [Vec (parameters s)] := tensorMap [_w,q] => yieldTensors [q]
  ((data.pipeMaps (parameterShift s a)).pairMaps seed).pipeMaps
    (ShiftEnclosure.projectSeed (rowLayout s).rowShift.shift)

theorem nativeDefectParam_fixed
    (s : Reduction.Layout n width c e m) (a : Sources s P) (w : Tensor P)
    (pass : IncludedAt (a.data w) (Reduction.certificate s).premise (Reduction.certificate s).conclusion)
    (offsetShells : ℕ) (b : TensorMap [P] [Vec (OffsetEnclosure.blockWidth (parameters s) offsetShells)])
    (reps : Finset (ℤ × ℤ)) (q : Fin (parameters s) → ℝ)
    (hq : q ∈ (decodePacked s a offsetShells b w reps).cert.params) :
    FixesCoefficient (nativeDefectParam s a) w q := by
  let t := (rowLayout s).rowShift.shift
  let v := shift s (a.data w)
  let link := nativeLinkedWitness s a w pass
  let sw := FrozenEnclosureCandidate.shiftWitness s.base.base link
  have wt : sw.val = v := rfl
  have shiftEval : (parameterShift s a).eval (.cons w .nil) = .cons v .nil :=
    (one ((parameterShift s a).eval (.cons w .nil))).trans
      (congrArg (fun x : Tensor (ShiftEnclosure.Data t) => Tuple.cons x .nil) (shiftPrefix_read s a w))
  have sign : 0 ≤ packedEntry v 0 ScalarField.stiffRadius.column := wt ▸ ShiftEnclosure.stiffRadius_nonneg t sw
  have scale (i : Fin (parameters s)) (_hi : i ∉ ShiftEnclosure.adjoints t) :
      packedEntry v (ShiftEnclosure.offScale t) i.val ≠ 0 :=
    wt ▸ (ShiftEnclosure.parameter_signs t sw).2 i
  change q ∈ Parameters.domain (ShiftEnclosure.adjoints t)
    (fun i => packedEntry v (ShiftEnclosure.offRadius t) i.val)
    (fun i => packedEntry v (ShiftEnclosure.offScale t) i.val) (packedEntry v 0 ScalarField.stiffRadius.column) at hq
  have fixed := Parameters.projection_fixed (ShiftEnclosure.adjoints t) _ _ sign scale hq
  unfold FixesCoefficient
  let Q : Tensor (Vec (parameters s)) := fun u => q (u 0)
  let r := (ShiftEnclosure.projectSeed t).eval (.cons v (.cons Q .nil))
  have eval : (nativeDefectParam s a).eval (.cons w (.cons Q .nil)) = r := by
    simp only [nativeDefectParam, TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval]
    change (ShiftEnclosure.projectSeed t).eval (((parameterShift s a).eval (.cons w .nil)).append
      (.cons Q .nil)) = r
    rw [shiftEval]
    rfl
  refine eval.trans ((one r).trans ?_)
  apply congrArg (fun f : Tensor (Vec (parameters s)) => Tuple.cons f .nil)
  funext u
  let i : Fin (parameters s) := u 0
  have eta : u = vecCoord i := funext fun j => Fin.cases rfl (fun t => Fin.elim0 t) j
  calc
    _ = r.get .here (vecCoord i) := congrArg (r.get .here) eta
    _ = _ := (shiftProject_eval t v q i).trans (congrFun fixed i)

end
end AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
