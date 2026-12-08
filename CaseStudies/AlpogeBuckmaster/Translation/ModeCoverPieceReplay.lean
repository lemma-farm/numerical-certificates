import Certificate.ModeCoverPieceReplay
import Translation.ModeCoverData
import Auxiliary.FarFieldValues

namespace AlpogeBuckmaster.Translation.ModeCoverPieceReplay

open NumericalCertificates RealNode Breakdown Breakdown.CertCell Breakdown.CertCell.TailBand
open ModeCoverLabels ModeCover
open ComplexNode.CoordinateEvaluation (gate gate_eq axis sum_scalar sum_gate_vec)
open private put add sumVectors from Certificate.ModeCoverPieceReplay

noncomputable section

private def scalarAt (x : Tuple Tensor [R0]) : ℝ := x.get .here FarField.scalarCoord

private theorem scalar_repr (x : Tuple Tensor [R0]) : x = scalarArgs [scalarAt x] := by
  rw [FarField.singleton_eq x]
  apply congrArg (fun t : Tensor R0 => (.cons t .nil : Tuple Tensor [R0]))
  funext a
  change x.get .here a = x.get .here FarField.scalarCoord
  exact congrArg (x.get .here) (funext fun i => Fin.elim0 i)

private theorem put_eval (a : Tuple Tensor [R0]) (i j : Fin n) :
    ((put i).eval a).get .here (vecCoord j) = if i = j then scalarAt a else 0 := by
  conv_lhs => rw [scalar_repr a]
  change (∑ _ : Coord [], scalarAt a * (gate j i : ℝ)) = _
  rw [sum_scalar, gate_eq]
  by_cases h : i = j
  · simp [h]
  · simp [h, Ne.symm h]

private theorem sumVectors_eval (maps : List (TensorMap T [Vec n])) (args : Tuple Tensor T) (i : Fin n) :
    ((sumVectors maps).eval args).get .here (vecCoord i) =
      (maps.map (fun m => (m.eval args).get .here (vecCoord i))).sum := by
  induction maps with
  | nil => rfl
  | cons a tail ih =>
    rw [sumVectors, TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval, List.map_cons, List.sum_cons, ← ih]
    generalize a.eval args = x
    generalize (sumVectors tail).eval args = y
    rw [FarField.singleton_eq x, FarField.singleton_eq y]
    change (∑ u : Coord [n], ∑ v : Coord [n],
      (x.get .here u+y.get .here v)*(gate i (axis u) : ℝ)*(gate i (axis v) : ℝ)) = _
    simp only [sum_gate_vec]
    rfl

theorem amplitudeVector_eval (f : Fin n → TensorMap T [R0]) (args : Tuple Tensor T) :
    (amplitudeVector f).eval args = .cons (fun u => scalarAt ((f (u 0)).eval args)) .nil := by
  let out := (amplitudeVector f).eval args
  change out = _
  rw [FarField.singleton_eq out]
  apply congrArg (fun t : Tensor (Vec n) => (.cons t .nil : Tuple Tensor [Vec n]))
  funext u
  change Coord [n] at u
  let j : Fin n := u 0
  have eta : vecCoord j = u := by
    funext i
    exact Fin.cases rfl (fun k => Fin.elim0 k) i
  change out.get .here u = scalarAt ((f j).eval args)
  rw [← eta]
  calc
    _ = ((List.ofFn fun i => (f i).pipeMaps (put i)).map
        (fun m => (m.eval args).get .here (vecCoord j))).sum := sumVectors_eval _ _ j
    _ = _ := by
      rw [List.map_ofFn, List.sum_ofFn]
      simp [TensorMap.pipeMaps_eval, put_eval]

def Bounds.decode (m : Bounds P nE nM) (w : Tensor P) : PieceData nE nM where
  epsFreq i := scalarAt ((m.epsFreq i).eval (.cons w .nil))
  muFreq i := scalarAt ((m.muFreq i).eval (.cons w .nil))
  epsInward i j p := scalarAt ((m.epsInward i j).eval (FarField.planeInput w p))
  epsOutward i j p := scalarAt ((m.epsOutward i j).eval (FarField.planeInput w p))
  muInward i j p := scalarAt ((m.muInward i j).eval (FarField.planeInput w p))
  muOutward i j p := scalarAt ((m.muOutward i j).eval (FarField.planeInput w p))

abbrev Passes (c : Certificate P Q) (w : Tensor P) :=
  ∀ ts, c.premise.Mem w ts → c.conclusion.Mem w ts

/-- Only the finite exceptional labels have nonzero membership and interaction
weights. Bind their inputs to the decoded period, frames and harmonic values. -/
structure SourceLinks (w : Tensor P) (D : CellLayerData k C nE nM)
    (t : HarmonicTable n) (x : Sources P k nE nM n) where
  seed : Parameter D → Tensor (Vec k)
  period : ∀ q, x.period.eval (.cons w (.cons (seed q) .nil)) = scalarArgs [D.cert.period q]
  epsFrame : ∀ i q, (x.epsFrame i).eval (.cons w (.cons (seed q) .nil)) =
    scalarArgs [((D.pieces q).epsP i).frame]
  muFrame : ∀ i q, (x.muFrame i).eval (.cons w (.cons (seed q) .nil)) =
    scalarArgs [((D.pieces q).muP i).frame]
  amplitudes : ∀ j q p, (x.amplitudes j).eval
      (.cons w (.cons (seed q) (scalarArgs [p.1,p.2]))) =
    .cons (fun u => t.amplitudes (D.bounds q) (ampOf (D.bounds q) j) (planePoint p) (u 0)) .nil

private def frequencyReplay (w : Tensor P) (D : CellLayerData k C nE nM) (ξ : Label)
    (seed : Parameter D → Tensor (Vec k))
    (period frame : TensorMap [P,Vec k] [R0]) (lower : TensorMap [P] [R0])
    (f : (Fin k → ℝ) → ℝ)
    (period_eq : ∀ q, period.eval (.cons w (.cons (seed q) .nil)) = scalarArgs [D.cert.period q])
    (frame_eq : ∀ q, frame.eval (.cons w (.cons (seed q) .nil)) = scalarArgs [f q])
    (pass : Passes (frequencyCertificate ξ period frame lower) w) :
    Replay w (shapes := [[]]) (frequencyMargin ξ)
      (frequencyQuery D f (scalarAt (lower.eval (.cons w .nil)))) where
  queries := FrequencyTests k
  domain := frequencyDomain P k
  values := frequencyArgsMap period frame lower
  encode a := .cons (seed a.1) (scalarArgs [(a.2 : ℝ)])
  admits a := ⟨fun _ => a.2.2, trivial⟩
  eval_eq a := by
    simp only [frequencyArgsMap, TensorMap.pairMaps_eval, TensorMap.pipeMaps_eval]
    change ((period.eval (.cons w (.cons (seed a.1) .nil))).append
      (frame.eval (.cons w (.cons (seed a.1) .nil)))).append
        ((lower.eval (.cons w .nil)).append (scalarArgs [(a.2 : ℝ)])) = _
    rw [period_eq a.1, frame_eq a.1, scalar_repr (lower.eval _)]
    rfl
  checks := pass

private def amplitudeReplay (w : Tensor P) (D : CellLayerData k C nE nM)
    (Z : Set Plane) (g : Region P FarField.PlaneTests)
    (admits : ∀ p ∈ Z, ∀ ε : ℝ, 0 < ε → g.Mem w (FarField.planeTests ε p))
    (t : HarmonicTable n) (x : Sources P k nE nM n) (links : SourceLinks w D t x)
    (j : Fin 4) (bound : TensorMap [P,R0,R0] [R0])
    (kernel : TensorMap [Vec n,R0,R0] [R0])
    (pass : Passes (amplitudeCertificate g (x.amplitudes j) bound kernel) w) :
    Replay w (shapes := [[]]) kernel
      (harmonicQuery D t j (fun p => scalarAt (bound.eval (FarField.planeInput w p))) (Z := Z)) where
  queries := SpatialTests k
  domain := ModeCoverData.withSeed k g
  values := amplitudeArgsMap (x.amplitudes j) bound
  encode a := .cons (links.seed a.1) (FarField.planeTests a.2.2 a.2.1)
  admits a := (ModeCoverData.withSeed_mem g w _ _ _).2 (admits a.2.1 a.2.1.2 _ a.2.2.2)
  eval_eq a := by
    simp only [amplitudeArgsMap, TensorMap.pairMaps_eval, TensorMap.pipeMaps_eval]
    change ((x.amplitudes j).eval (.cons w (.cons (links.seed a.1) (scalarArgs [a.2.1.1.1,a.2.1.1.2])))).append
      ((bound.eval (FarField.planeInput w a.2.1)).append (scalarArgs [(a.2.2 : ℝ)])) = _
    rw [links.amplitudes j a.1 a.2.1, scalar_repr (bound.eval _)]
    rfl
  checks := pass

structure LabelPasses (w : Tensor P) (s : Layout nE nM) (ι : Label) (t : HarmonicTable n)
    (x : Sources P k nE nM n) (b : Bounds P nE nM) (g : Region P FarField.PlaneTests) : Prop where
  epsFreq : ∀ β, signedMember (s.eps β) (labelHarmonic s.azimuth ι) = true →
    Passes (frequencyCertificate (labelHarmonic s.azimuth ι) x.period (x.epsFrame β) (b.epsFreq β)) w
  muFreq : ∀ β, signedMember (s.mu β) (labelHarmonic s.azimuth ι) = true →
    Passes (frequencyCertificate (labelHarmonic s.azimuth ι) x.period (x.muFrame β) (b.muFreq β)) w
  epsIn : ∀ β j, Passes (amplitudeCertificate g (x.amplitudes j) (b.epsInward β j)
    (t.inwardMargin (s.eps β) (labelHarmonic s.azimuth ι))) w
  epsOut : ∀ β j, Passes (amplitudeCertificate g (x.amplitudes j) (b.epsOutward β j)
    (t.outwardMargin (s.eps β) (labelHarmonic s.azimuth ι))) w
  muIn : ∀ β j, Passes (amplitudeCertificate g (x.amplitudes j) (b.muInward β j)
    (t.inwardMargin (s.mu β) (labelHarmonic s.azimuth ι))) w
  muOut : ∀ β j, Passes (amplitudeCertificate g (x.amplitudes j) (b.muOutward β j)
    (t.outwardMargin (s.mu β) (labelHarmonic s.azimuth ι))) w

/-- Decode the common piece table and use its own checked margin kernels to
prove the replay for an exceptional label. -/
def pieceReplays (w : Tensor P) (D : CellLayerData k C nE nM) (s : Layout nE nM)
    (ι : Label) (t : HarmonicTable n) (x : Sources P k nE nM n) (links : SourceLinks w D t x)
    (b : Bounds P nE nM) (g : Region P FarField.PlaneTests) (Z : Set Plane)
    (admits : ∀ p ∈ Z, ∀ ε : ℝ, 0 < ε → g.Mem w (FarField.planeTests ε p))
    (h : LabelPasses w s ι t x b g) :
    PieceReplays w D s ι t Z (b.decode w) where
  eps_freq i hm := frequencyReplay w D (labelHarmonic s.azimuth ι) links.seed x.period (x.epsFrame i)
    (b.epsFreq i) (fun q => ((D.pieces q).epsP i).frame) links.period (links.epsFrame i) (h.epsFreq i hm)
  mu_freq i hm := frequencyReplay w D (labelHarmonic s.azimuth ι) links.seed x.period (x.muFrame i)
    (b.muFreq i) (fun q => ((D.pieces q).muP i).frame) links.period (links.muFrame i) (h.muFreq i hm)
  eps_inward i j := amplitudeReplay w D Z g admits t x links j (b.epsInward i j) _ (h.epsIn i j)
  eps_outward i j := amplitudeReplay w D Z g admits t x links j (b.epsOutward i j) _ (h.epsOut i j)
  mu_inward i j := amplitudeReplay w D Z g admits t x links j (b.muInward i j) _ (h.muIn i j)
  mu_outward i j := amplitudeReplay w D Z g admits t x links j (b.muOutward i j) _ (h.muOut i j)

def localPieces_of_passes (w : Tensor P) (D : CellLayerData k C nE nM) (s : Layout nE nM)
    (bucket : s.Bucket) (x : Sources P k nE nM (Fintype.card s.harmonics))
    (links : SourceLinks w D (harmonicTable s) x)
    (b : Bounds P nE nM) (g : Region P FarField.PlaneTests) (Z : Set Plane)
    (admits : ∀ p ∈ Z, ∀ ε : ℝ, 0 < ε → g.Mem w (FarField.planeTests ε p))
    (h : ∀ ι, s.representative bucket = some ι → LabelPasses w s ι (harmonicTable s) x b g) :
    LocalPieces w D s bucket Z (b.decode w) :=
  fun ι hi => pieceReplays w D s ι (harmonicTable s) x links b g Z admits (h ι hi)

end
end AlpogeBuckmaster.Translation.ModeCoverPieceReplay
