import Translation.TreeCandidateGaugeProgram

namespace AlpogeBuckmaster.Translation.TreeCandidateGaugeProgram
open NumericalCertificates RealNode ComplexNode Breakdown.CertCell
open TreeCandidate TreeCandidate.Program TreeGauge
open private zeroCheck product liftCheck guard codeOK modeOK from Translation.TreeCandidateGaugeProgram
noncomputable section

/-- The finite residual shapes and maps, before a candidate is evaluated
or the native indices are transported to the paper rows. -/
structure StaticViews (P : TensorTy) (n width slaved classes patches pressureRows geometryRows : ℕ)
    (rows variableCount : Fin n → ℕ) (credits : Fin patches → ℕ) where
  cell : ∀ K, Values P (CMat (rows K) (rows K))
  direction : ∀ K, Values P (CMat (rows K) classes)
  credit : ∀ j, Values P (CMat (credits j) classes)
  rowVec : ∀ K, Values P (CMat (variableCount K) slaved)
  variableDirection : ∀ K, Values P (CMat (variableCount K) classes)
  deleted : ∀ K, Values P (Flags (variableCount K))
  imag : Values P (Flags slaved)
  slavedDirection : Values P (CMat slaved classes)
  conjugateDirection : Values P (CMat slaved classes)
  incidenceDirection : Values P (Mat classes classes)
  incidenceWeight : Values P (Vec classes)
  incidence : Values P (Mat classes classes)
  coverDirection : Values P (Mat pressureRows classes)
  coverMoment : Values P (Vec pressureRows)
  geometryStrict : Values P (Flags geometryRows)
  geometryCoordinate : Values P (Vec geometryRows)
  codeValid : Bool
  modeValid : Bool

variable {rows variableCount : Fin n → ℕ} {credits : Fin patches → ℕ}
  (a : StaticViews P n width slaved classes patches pressureRows geometryRows rows variableCount credits)

private def staticPart : Values P (CMat slaved classes) :=
  (collect (.cons a.imag (.cons a.slavedDirection (.cons a.conjugateDirection .nil)))).pipeMaps
    (partDirections slaved classes)

private def staticCellChecks (K : Fin n) : List (Region P (Tests width)) :=
  [zeroCheck (product (a.cell K) (a.direction K)),
   zeroCheck (product ((a.cell K).pipeMaps (adjoint (rows K))) (a.direction K)),
   liftCheck (ss := [[variableCount K,classes]]) (.cons (a.deleted K) (.cons (a.variableDirection K)
      (.cons (product (a.rowVec K) (staticPart a)) .nil))) (transportResidual (variableCount K) classes)]

private def staticBasicChecks : List (Region P (Tests width)) :=
  [liftCheck (ss := [[classes],[classes,classes]])
      (.cons a.incidenceDirection (.cons a.incidenceWeight (.cons a.incidence .nil))) (incidenceChecks classes),
   liftCheck (ss := [[pressureRows]])
      (.cons a.coverDirection (.cons a.coverMoment .nil)) (coverChecks pressureRows classes),
   liftCheck (ss := [[geometryRows]])
      (.cons a.geometryStrict (.cons a.geometryCoordinate .nil)) (geometry geometryRows),
   guard a.codeValid, guard a.modeValid]

def StaticViews.regions : List (Region P (Tests width)) :=
  staticBasicChecks a ++ (List.finRange n).flatMap (staticCellChecks a) ++
    (List.finRange patches).map (fun j => zeroCheck (a.credit j))

def StaticViews.certificate : Certificate P (Tests width) :=
  Program.certificate a.regions

variable {D : CellLayerData k C nE nM} {R : CellCalculus.CellCalculusEntry D}
  {s : TreeCandidate.Layout R} {c : Packed.Codes s}

def Layout.staticViews (l : Layout P s c) :
    StaticViews P D.mesh.count s.width s.slaved s.gaugeClasses R.creditCount l.pressureRows l.skeletonRows
      s.rows l.variableCount (fun j => (R.creditPatch j).dataCount) where
  cell := l.cell
  direction := l.direction
  credit := l.credit
  rowVec := l.rowVec
  variableDirection := l.variableDirection
  deleted := l.deleted
  imag := l.imag
  slavedDirection := l.slavedDirection
  conjugateDirection := l.conjugateDirection
  incidenceDirection := l.incidenceDirection
  incidenceWeight := l.incidenceWeight
  incidence := l.incidence
  coverDirection := l.coverDirection
  coverMoment := l.coverMoment
  geometryStrict := l.geometryStrict
  geometryCoordinate := l.geometryCoordinate
  codeValid := codeOK s c
  modeValid := modeOK s

theorem Layout.static_certificate (l : Layout P s c) :
    l.staticViews.certificate = certificate l := rfl

end
end AlpogeBuckmaster.Translation.TreeCandidateGaugeProgram
