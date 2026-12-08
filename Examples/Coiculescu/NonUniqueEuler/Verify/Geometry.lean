/-! Rational contour geometry, the pinned run domains, and cyclic winding indices. -/

namespace NonUniqueEuler.Verify

/-- A rectangle `[x0, x1] × [y0, y1]` with rational vertices (JSON order `[x0, x1, y0, y1]`;
the core mirror of the statement-layer `QRect`). -/
structure Rect where
  x0 : Rat
  x1 : Rat
  y0 : Rat
  y1 : Rat
deriving Repr, DecidableEq, Inhabited

/-- `max 0 (min u 1)` (`clamp01Q` of `Defs/Verify/Contour.lean`). -/
def clampQ (u : Rat) : Rat := max 0 (min u 1)

/-- The boundary point with parameter `t` (the formula of `QRect.bdryPtQ`):
`(x0 + (x1 - x0)(c(t) - c(t-2)), y0 + (y1 - y0)(c(t-1) - c(t-3)))`, `c = clampQ`. -/
def Rect.ptQ (R : Rect) (t : Rat) : Rat × Rat :=
  (R.x0 + (R.x1 - R.x0) * (clampQ t - clampQ (t - 2)),
   R.y0 + (R.y1 - R.y0) * (clampQ (t - 1) - clampQ (t - 3)))

/-- A segment of the contour: the parameter interval `[t0, t1]`. -/
structure Seg where
  t0 : Rat
  t1 : Rat
deriving Repr, DecidableEq, Inhabited

/-- The midpoint parameter (Python: the midpoint of the two end points). -/
def Seg.mid (s : Seg) : Rat := (s.t0 + s.t1) / 2

/-- The two segment types of Part II Proposition A.4: `P` (the box misses `(-∞, 0]`) and `N` (the box
misses `[0, ∞)`). The core mirror of `SegKind` (`Defs/Verify/Winding.lean`). -/
inductive SegTy where
  | P
  | N
deriving Repr, DecidableEq, Inhabited

/-- `true` for type `N`. -/
def SegTy.isN : SegTy → Bool
  | .P => false
  | .N => true

/-- The cyclic successor of a segment index among `n` (as in `Defs/Verify/Winding.lean`). -/
def cycNext (n i : Nat) : Nat := if i + 1 = n then 0 else i + 1

/-- The cyclic predecessor of a segment index among `n` (as in `Defs/Verify/Winding.lean`). -/
def cycPrev (n i : Nat) : Nat := if i = 0 then n - 1 else i - 1

/-- The start point of segment `i` is a junction: exactly one of the segments `cycPrev n i`, `i`
is of type N. -/
def isJunction (n : Nat) (κ : Nat → SegTy) (i : Nat) : Bool :=
  (κ (cycPrev n i)).isN != (κ i).isN

/-- The term of segment `i` in the indicator sum (as `junctionSum` of `Defs/Verify/Winding.lean`):
for a type-N segment, `+x(i+1)` if its end point is a junction and `-x(i)` if its start point is
one. -/
def junctionTerm (n : Nat) (κ : Nat → SegTy) (x : Nat → Int) (i : Nat) : Int :=
  if (κ i).isN then
    (if (κ (cycNext n i)).isN then 0 else x (cycNext n i)) -
      (if (κ (cycPrev n i)).isN then 0 else x i)
  else 0

/-- The indicator sum `Σ_{i<n} junctionTerm n κ x i` (Python's `w`). -/
def junctionSumC (n : Nat) (κ : Nat → SegTy) (x : Nat → Int) : Int :=
  (List.range n).foldl (fun acc i => acc + junctionTerm n κ x i) 0

/-- A cell of a certificate file: an interval `[lo, hi]` of `G` and a rectangle (the core
mirror of the statement-layer `CertCell`). -/
structure CellSpec where
  lo : Rat
  hi : Rat
  rect : Rect
deriving Repr, DecidableEq, Inhabited

/-- The two runs: (N1′) (`sector3-count`) and (N2′) (`sector3-gap`). -/
inductive Item where
  | count
  | gap
deriving Repr, DecidableEq

/-- `G_max = d = 5764607523034235 · 2^-58` (`G_MAX_Q`). -/
def gmaxQ : Rat := 5764607523034235 / 288230376151711744

/-- `R_A = [9/200, 3] × [-5, 3]` (`RECT_A`). -/
def rectA : Rect := ⟨9 / 200, 3, -5, 3⟩

/-- `211/2500` (`SIGMA_GAP`). -/
def sigmaGap : Rat := 211 / 2500

/-- `rectangle_ok(item, rect)`: for (N1′) the rectangle is `R_A`; for (N2′),
`x0 = 211/2500 < x1`, `y0 < y1`, and the rectangle lies in `R_A`. -/
def rectOK : Item → Rect → Bool
  | .count, R => decide (R = rectA)
  | .gap, R =>
    decide (R.x0 = sigmaGap) && decide (R.x0 < R.x1) && decide (R.y0 < R.y1) &&
      decide (rectA.x0 ≤ R.x0) && decide (R.x1 ≤ rectA.x1) && decide (rectA.y0 ≤ R.y0) &&
      decide (R.y1 ≤ rectA.y1)

end NonUniqueEuler.Verify
