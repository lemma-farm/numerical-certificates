import Auxiliary.CoefficientEnclosurePoint
import Batteries.Tactic.OpenPrivate

namespace AlpogeBuckmaster.Translation.CoefficientEnclosure
open Breakdown Breakdown.CertCell
open Breakdown.PieceWeights
open Breakdown.CertCell.TailBand
open private PointData.combine from Auxiliary.CoefficientEnclosurePoint
noncomputable section

/-- Sample the physical fields of one epsilon piece. Membership, frequency
and harmonic contributions may be exact or supplied by a setwise bound. -/
def epsPoint (e : EpsPiece) (y : Space) (member freq : ℝ)
    (inner outer : Fin 4 → ℝ) : EpsPoint :=
  ⟨member,e.wt y,wtGrad e.wt y,e.share1 y,e.share2 y,e.len y,e.t0 y,e.t1 y,e.t2 y,e.t3 y,
    e.scale y,e.speed y,e.frame,freq,inner,outer⟩

def muPoint (m : MuPiece) (y : Space) (member freq iW iG oW oG : ℝ) : MuPoint :=
  ⟨member,m.wt y,wtGrad m.wt y,m.share y,m.t4 y,m.eta,m.speed y,m.frame,freq,iW,iG,oW,oG⟩

def pointData (m : PieceWeights C nE nM) (h : HarmonicBounds) (wt : Space → ℝ)
    (c : C) (y : Space) (eps : Fin nE → EpsPoint) (mu : Fin nM → MuPoint) : PointData nE nM where
  eps := eps
  mu := mu
  convD := m.convD c y
  convZ := m.convZ c y
  hessD := ModeWeights.secondDerivNorm (m.convD c) y
  hessZ := ModeWeights.secondDerivNorm (m.convZ c) y
  c := m.c
  cμ := m.cμ
  weight := wt y
  supVort := h.supVort y
  supGradVort := h.supGradVort y
  harmonicSum := harmonicSum h y

def exactPointData (m : PieceWeights C nE nM) (P : ℝ) (h : HarmonicBounds) (wt : Space → ℝ)
    (mm : ℕ) (ι : ℤ × ℤ) (p : ℝ × ℝ) : PointData nE nM :=
  let y := planePoint p
  let ξ := labelHarmonic mm ι
  pointData m h wt (m.classOf ξ) y
    (fun i => let e := m.epsP i
      epsPoint e y (ModeWeights.ind (inPiece e.modes ξ)) |frameFreq P e.frame ξ|
        (fun j => inward h e.modes (ampOf h j) ξ y)
        (fun j => outward h e.modes (ampOf h j) ξ y))
    (fun i => let u := m.muP i
      muPoint u y (ModeWeights.ind (inPiece u.modes ξ)) |frameFreq P u.frame ξ|
        (inward h u.modes h.ampW ξ y) (inward h u.modes h.ampGradW ξ y)
        (outward h u.modes h.ampW ξ y) (outward h u.modes h.ampGradW ξ y))

/-- The point program for the paper's exact coefficients. All harmonic
contributions are sums over the supplied finite harmonic support. -/
def modeCoefficients (m : PieceWeights C nE nM) (P : ℝ) (h : HarmonicBounds) (wt : Space → ℝ)
    (mm : ℕ) (ι : ℤ × ℤ) (p : ℝ × ℝ) : ModeCoefficients :=
  (exactPointData m P h wt mm ι p).coefficients

theorem modeCoefficients_eq (m : PieceWeights C nE nM) (P : ℝ) (h : HarmonicBounds) (wt : Space → ℝ)
    (mm : ℕ) (ι : ℤ × ℤ) (p : ℝ × ℝ) :
    modeCoefficients m P h wt mm ι p = ModeCoefficients.ofPieces m P h wt mm ι p := by
  rw [modeCoefficients,PointData.coefficients_eq]
  rfl

def lowPointData (B : SetPieceBounds C nE nM) (m : PieceWeights C nE nM) (h : HarmonicBounds)
    (wt : Space → ℝ) (p : ℝ × ℝ) : PointData nE nM :=
  let y := planePoint p
  pointData m h wt B.cls y
    (fun i => epsPoint (m.epsP i) y (bit (B.epsMember i)) (B.epsFreqLow i)
      (fun j => B.epsInward i j p) (fun j => B.epsOutward i j p))
    (fun i => muPoint (m.muP i) y (bit (B.muMember i)) (B.muFreqLow i)
      (B.muInward i 0 p) 0 (B.muOutward i 0 p) (B.muOutward i 1 p))

/-- The setwise and exact evaluators use the same scalar and sum programs. -/
def lowCoefficients (B : SetPieceBounds C nE nM) (m : PieceWeights C nE nM) (h : HarmonicBounds)
    (wt : Space → ℝ) (p : ℝ × ℝ) : PointCoef :=
  let v := (lowPointData B m h wt p).coefficients
  ⟨v.hess,v.curlHess,v.curl,v.strain,v.velocity,0⟩

theorem lowCoefficients_eq (B : SetPieceBounds C nE nM) (m : PieceWeights C nE nM) (h : HarmonicBounds)
    (wt : Space → ℝ) (p : ℝ × ℝ) :
    lowCoefficients B m h wt p = B.lowCoef m h wt p := by
  simp only [lowCoefficients,PointData.coefficients_eq,PointData.terms,PointData.combine,
    lowPointData,pointData,epsPoint,muPoint,EpsPoint.terms,MuPoint.terms,
    SetPieceBounds.lowCoef,SetPieceBounds.shareHatHigh,SetPieceBounds.curlLow,
    SetPieceBounds.gradLow,SetPieceBounds.velLow,sub_zero,pow_two]

end
end AlpogeBuckmaster.Translation.CoefficientEnclosure
