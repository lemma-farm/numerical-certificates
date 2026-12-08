import Certificate.ModeCoverData
import Certificate.ModeCoverLabels
import Certificate.ModeCover

namespace AlpogeBuckmaster.Translation.ModeCoverPieceReplay

open NumericalCertificates RealNode ModeCoverLabels ModeCover
open FarField (PlaneTests)

abbrev FrequencyTests (k : ℕ) := [Vec k,R0]
abbrev SpatialTests (k : ℕ) := Vec k :: PlaneTests

/-- These programs take the common parameter seed, so the period,
frames and amplitudes are sampled on the same admissible parameter. -/
structure Sources (P : TensorTy) (k nE nM harmonics : ℕ) where
  period : TensorMap [P,Vec k] [R0]
  epsFrame : Fin nE → TensorMap [P,Vec k] [R0]
  muFrame : Fin nM → TensorMap [P,Vec k] [R0]
  amplitudes : Fin 4 → TensorMap [P,Vec k,R0,R0] [Vec harmonics]

/-- The same finite scalar slots define the decoded piece bounds and feed
the margin kernels at each query. -/
structure Bounds (P : TensorTy) (nE nM : ℕ) where
  epsFreq : Fin nE → TensorMap [P] [R0]
  muFreq : Fin nM → TensorMap [P] [R0]
  epsInward : Fin nE → Fin 4 → TensorMap [P,R0,R0] [R0]
  epsOutward : Fin nE → Fin 4 → TensorMap [P,R0,R0] [R0]
  muInward : Fin nM → Fin 4 → TensorMap [P,R0,R0] [R0]
  muOutward : Fin nM → Fin 4 → TensorMap [P,R0,R0] [R0]

private def put (i : Fin n) : TensorMap [R0] [Vec n] :=
  tensorMap [x] =>
    letTensor v : Vec n := ∑ᵀ (j) over [x] => x*δ[j,.integer i.val];
    yieldTensors [v]

private def add : TensorMap [Vec n,Vec n] [Vec n] :=
  tensorMap [a,b] =>
    letTensor u : Vec n := ∑ᵀ (i) over [a[i] as x,b[i] as y] => x+y;
    yieldTensors [u]

private def sumVectors : List (TensorMap T [Vec n]) → TensorMap T [Vec n]
  | [] => .bind (t := Vec n) (∑ᵀ (i) over [] => 0) (.ret (.cons .here .nil))
  | a :: tail => (a.pairMaps (sumVectors tail)).pipeMaps add

/-- Assemble one scalar emitter per supported harmonic. A caller can provide
explicit zero maps for labels absent from its packed dictionary. -/
def amplitudeVector (f : Fin n → TensorMap T [R0]) : TensorMap T [Vec n] :=
  sumVectors (List.ofFn fun i => (f i).pipeMaps (put i))

def frequencyDomain (P : TensorTy) (k : ℕ) : Region P (FrequencyTests k) :=
  ⟨[[]],tensorMap [_w,_seed,ε] => yieldTensors [ε]⟩

def frequencyArgsMap (period frame : TensorMap [P,Vec k] [R0]) (lower : TensorMap [P] [R0]) :
    TensorMap (P :: FrequencyTests k) [R0,R0,R0,R0] :=
  let ps : TensorMap (P :: FrequencyTests k) [P,Vec k] :=
    tensorMap [w,seed,_ε] => yieldTensors [w,seed]
  let data : TensorMap (P :: FrequencyTests k) [P] := .ret (.cons .here .nil)
  let slack : TensorMap (P :: FrequencyTests k) [R0] := tensorMap [_w,_seed,ε] => yieldTensors [ε]
  (ps.pipeMaps (period.pairMaps frame)).pairMaps ((data.pipeMaps lower).pairMaps slack)

def frequencyCertificate (ξ : Label) (period frame : TensorMap [P,Vec k] [R0])
    (lower : TensorMap [P] [R0]) : Certificate P (FrequencyTests k) :=
  checked (shapes := [[]]) (frequencyDomain P k) (frequencyArgsMap period frame lower)
    (frequencyMargin ξ)

def amplitudeArgsMap (amps : TensorMap [P,Vec k,R0,R0] [Vec n])
    (bound : TensorMap [P,R0,R0] [R0]) : TensorMap (P :: SpatialTests k) [Vec n,R0,R0] :=
  let query : TensorMap (P :: SpatialTests k) [P,Vec k,R0,R0] :=
    tensorMap [w,q,_ε,r,z] => yieldTensors [w,q,r,z]
  let plane : TensorMap (P :: SpatialTests k) [P,R0,R0] :=
    tensorMap [w,_q,_ε,r,z] => yieldTensors [w,r,z]
  let slack : TensorMap (P :: SpatialTests k) [R0] := tensorMap [_w,_q,ε,_r,_z] => yieldTensors [ε]
  (query.pipeMaps amps).pairMaps ((plane.pipeMaps bound).pairMaps slack)

def amplitudeCertificate (g : Region P PlaneTests) (amps : TensorMap [P,Vec k,R0,R0] [Vec n])
    (bound : TensorMap [P,R0,R0] [R0]) (kernel : TensorMap [Vec n,R0,R0] [R0]) :
    Certificate P (SpatialTests k) :=
  checked (shapes := [[]]) (ModeCoverData.withSeed k g) (amplitudeArgsMap amps bound) kernel

end AlpogeBuckmaster.Translation.ModeCoverPieceReplay
