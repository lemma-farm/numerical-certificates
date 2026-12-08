import Certificate.Scalars
import NumericalCertificates.Auxiliary
import PaperDefinitions

namespace AlpogeBuckmaster.Translation.ModeCoverLabels

open Breakdown.CertCell NumericalCertificates

abbrev Label := ℤ × ℤ

/-- A finite outer support for piece membership and harmonic convolutions. -/
structure Layout (nE nM : ℕ) where
  azimuth : ℕ
  eps : Fin nE → Finset Label
  mu : Fin nM → Finset Label
  harmonics : Finset Label
  extra : Finset Label

def Layout.pieceSupport (s : Layout nE nM) : Finset Label :=
  Finset.univ.biUnion s.eps ∪ Finset.univ.biUnion s.mu

def Layout.harmonicExceptions (s : Layout nE nM) : Finset Label :=
  let shifts := (s.pieceSupport ×ˢ s.harmonics).image (fun p => p.1 - p.2)
  let support := s.pieceSupport ∪ shifts
  support ∪ support.image Neg.neg

/-- This recovers a lattice label from its two harmonics when the azimuth order is positive. -/
def inverseLabel (mm : ℕ) (ξ : Label) : Label :=
  let a := ξ.2 / (mm : ℤ)
  (a, (ξ.1 + a) / 2)

def Layout.exceptions (s : Layout nE nM) : Finset Label :=
  s.extra ∪ s.harmonicExceptions.image (inverseLabel s.azimuth)

abbrev Layout.Bucket (s : Layout nE nM) := s.exceptions ⊕ Bool

def Layout.classify (s : Layout nE nM) (ι : Label) : s.Bucket :=
  if h : ι ∈ s.exceptions then .inl ⟨ι,h⟩ else .inr (ι.1 == 0)

/-- Classes can be installed on the paper's harmonic domain from one finite table. -/
def Layout.classOf (s : Layout nE nM) (classes : s.Bucket → C) (ξ : Label) : C :=
  classes (s.classify (inverseLabel s.azimuth ξ))

def Layout.representative (s : Layout nE nM) : s.Bucket → Option Label
  | .inl ι => some ι
  | .inr _ => none

def Layout.isAxial (s : Layout nE nM) : s.Bucket → Bool
  | .inl ι => ι.val.1 == 0
  | .inr axial => axial

/-- Numerical bounds used for one bucket's exceptional label. A tail bucket
has no piece membership or inward and outward contributions. -/
structure PieceData (nE nM : ℕ) where
  epsFreq : Fin nE → ℝ
  muFreq : Fin nM → ℝ
  epsInward : Fin nE → Fin 4 → ℝ × ℝ → ℝ
  epsOutward : Fin nE → Fin 4 → ℝ × ℝ → ℝ
  muInward : Fin nM → Fin 4 → ℝ × ℝ → ℝ
  muOutward : Fin nM → Fin 4 → ℝ × ℝ → ℝ

def signedMember (T : Finset Label) (ι : Label) : Bool :=
  decide (ι ∈ T ∨ -ι ∈ T)

/-- The inward sum uses only the first sign admitted to the piece. -/
def inwardWeight (T : Finset Label) (ξ β : Label) : ℕ :=
  if ξ ∈ T then (if ξ - β ∈ T then 0 else 1)
  else if -ξ ∈ T then (if -ξ - β ∈ T then 0 else 1) else 0

/-- Both signs contribute to the outward sum if both shifts enter the piece. -/
def outwardWeight (T : Finset Label) (ξ β : Label) : ℕ :=
  (if ξ ∉ T ∧ ξ + β ∈ T then 1 else 0) +
  (if -ξ ∉ T ∧ -ξ + β ∈ T then 1 else 0)

def frequency (period frame : Slot Γ R0) (ξ : Label) : Step Γ R0 :=
  ∑ᵀ over [period,frame] =>
    2 * Expr.pi * Expr.toReal (.integer ξ.1) / period + frame * Expr.toReal (.integer ξ.2)

def frequencyMargin (ξ : Label) : TensorMap [R0,R0,R0,R0] [R0] :=
  tensorMap [period,frame,lower,ε] =>
    letTensor freq : R0 := frequency period frame ξ;
    letTensor margin : R0 := ∑ᵀ over [freq,lower,ε] => ε + (|freq|-lower);
    yieldTensors [margin]

def harmonicWeight (n : ℕ) (weight : ℕ → ℕ) (i : Expr V .int) : Expr V .real :=
  Expr.sumRange n fun a => δ[i, .integer a] * Expr.toReal (.integer (weight a))

/-- The finite table has one amplitude per harmonic. The static integer weights
encode membership and may count one harmonic twice for the outward sum. -/
def harmonicMargin (n : ℕ) (weight : ℕ → ℕ) :
    TensorMap [vector .real n,R0,R0] [R0] :=
  tensorMap [amps,bound,ε] =>
    letTensor weighted : R0 := ∑ᵀ over [amps[i]] => harmonicWeight n weight i * amps;
    letTensor margin : R0 := ∑ᵀ over [weighted,bound,ε] => ε + (bound-weighted);
    yieldTensors [margin]

/-- The program reads a fixed enumeration of the supported harmonics. If the
query has fewer harmonics, its table pads missing amplitudes with zero. -/
structure HarmonicTable (n : ℕ) where
  label : Fin n → Label
  injective : Function.Injective label

def HarmonicTable.support (t : HarmonicTable n) : Finset Label := Finset.univ.image t.label

def HarmonicTable.weight (t : HarmonicTable n) (w : Label → ℕ) (i : ℕ) : ℕ :=
  if hi : i < n then w (t.label ⟨i,hi⟩) else 0

def HarmonicTable.inwardMargin (t : HarmonicTable n) (T : Finset Label) (ξ : Label) :=
  harmonicMargin n (t.weight (inwardWeight T ξ))

def HarmonicTable.outwardMargin (t : HarmonicTable n) (T : Finset Label) (ξ : Label) :=
  harmonicMargin n (t.weight (outwardWeight T ξ))

end AlpogeBuckmaster.Translation.ModeCoverLabels
