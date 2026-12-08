import PaperDefinitions

namespace AlpogeBuckmaster.Translation.CellCalculusLayout
open Breakdown.CertCell CellCalculus
open Breakdown.CellCert.CellAnalysis Breakdown.CellCert.CellFormula
noncomputable section

abbrev sideCount (axis : Bool) := if axis then 3 else 4
abbrev cornerCount (axis : Bool) := if axis then 2 else 4

/-- Faces are ordered by the two radii and then the two heights. At the axis
the inner-radius face is omitted. -/
def sideTag (axis : Bool) (s : Fin (sideCount axis)) : Fin 4 :=
  ⟨if axis then s.val+1 else s.val, by
    have h := s.isLt
    cases axis <;> simp_all [sideCount]
    omega⟩

def sideIndex (axis : Bool) (e : Fin 4) (_allowed : axis = true → e ≠ 0) : Fin (sideCount axis) :=
  ⟨if axis then e.val-1 else e.val, by
    have h := e.isLt
    cases axis <;> simp_all [sideCount]
    omega⟩

theorem sideTag_allowed {axis : Bool} (s : Fin (sideCount axis)) : axis = true → sideTag axis s ≠ 0 := by
  rintro rfl h
  have eq := congrArg Fin.val h
  change s.val + 1 = 0 at eq
  omega

@[simp] theorem sideTag_index (axis : Bool) (e : Fin 4) (allowed : axis = true → e ≠ 0) :
    sideTag axis (sideIndex axis e allowed) = e := by
  apply Fin.ext
  cases axis
  · rfl
  · change e.val-1+1 = e.val
    have pos : 0 < e.val := Nat.pos_of_ne_zero (fun h => allowed rfl (Fin.ext h))
    omega

@[simp] theorem sideIndex_tag (axis : Bool) (s : Fin (sideCount axis)) :
    sideIndex axis (sideTag axis s) (sideTag_allowed s) = s := by
  apply Fin.ext
  cases axis
  · rfl
  · change s.val+1-1 = s.val
    omega

def cornerTag (axis : Bool) (i : Fin (cornerCount axis)) : Fin 2 × Fin 2 :=
  (⟨if axis then 1 else i.val/2, by
    have h := i.isLt
    cases axis <;> simp_all [cornerCount]
    omega⟩, ⟨i.val%2,by omega⟩)

def cornerIndex (axis : Bool) (p : Fin 2 × Fin 2) : Fin (cornerCount axis) :=
  ⟨if axis then p.2.val else 2*p.1.val+p.2.val, by
    have a := p.1.isLt
    have b := p.2.isLt
    cases axis <;> simp_all [cornerCount]
    omega⟩

theorem cornerTag_allowed {axis : Bool} (i : Fin (cornerCount axis)) :
    axis = true → (cornerTag axis i).1 ≠ 0 := by
  rintro rfl h
  exact (by decide : (1 : ℕ) ≠ 0) (congrArg Fin.val h)

theorem cornerTag_index (axis : Bool) (p : Fin 2 × Fin 2) (allowed : axis = true → p.1 ≠ 0) :
    cornerTag axis (cornerIndex axis p) = p := by
  have a := p.1.isLt
  have b := p.2.isLt
  apply Prod.ext <;> apply Fin.ext
  · cases axis
    · change (2*p.1.val+p.2.val)/2 = p.1.val
      omega
    · change 1 = p.1.val
      have hp : p.1.val ≠ 0 := fun h => allowed rfl (Fin.ext h)
      omega
  · cases axis
    · change (2*p.1.val+p.2.val)%2 = p.2.val
      omega
    · change p.2.val%2 = p.2.val
      omega

def cornerAt (axis : Bool) (p : Fin 2 × Fin 2) : Option (Fin (cornerCount axis)) :=
  if axis = true ∧ p.1 = 0 then none else some (cornerIndex axis p)

def endPair (e : Fin 4) (j : Fin 2) : Fin 2 × Fin 2 :=
  if e = 0 then (0,j) else if e = 1 then (1,j) else if e = 2 then (j,0) else (j,1)

def point (K : CellBox) (p : Fin 2 × Fin 2) : ℝ × ℝ :=
  (if p.1 = 0 then K.r₁ else K.r₂, if p.2 = 0 then K.z₁ else K.z₂)

def face (K : CellBox) (testCoef : ℝ → ℝ → ℕ → ℕ → ℝ) (e : Fin 4) : FaceSegment :=
  let radial := decide (e.val < 2)
  let level := if e.val=0 then K.r₁ else if e.val=1 then K.r₂ else if e.val=2 then K.z₁ else K.z₂
  let lower := if radial then K.z₁ else K.r₁
  let upper := if radial then K.z₂ else K.r₂
  ⟨radial,level,(if radial then K.r₁+K.r₂ else K.z₁+K.z₂)-level,lower,upper,testCoef lower upper⟩

def sideSegments (axis : Bool) (e : Fin 4) : Finset (Fin (sideCount axis)) :=
  if h : axis = true → e ≠ 0 then {sideIndex axis e h} else ∅

/-- Both segment tables run over complete cell sides. Their test vectors use
the same physical interval for every mode in the cell. -/
def modeLayout (M : CellMesh) (m : ℕ) (K : Fin M.count) (axis : Bool) (bases : CellBases)
    (testCoef : ℝ → ℝ → ℕ → ℕ → ℝ) (ι : ℤ × ℤ) : CellLayout :=
  let box := M.box K
  let side s := face box testCoef (sideTag axis s)
  let c i := point box (cornerTag axis i)
  {order := m,box := box,bases := bases,modes := {ι.1},degCoef := M.volumeDeg K ι,
   degSide := (M.skeletonDeg K ι).toNat,segCount := sideCount axis,segment := side,
   presCount := sideCount axis,presSegment := side,cornerCount := cornerCount axis,corner := c,
   cornerOther := fun i => (box.r₁+box.r₂-(c i).1,box.z₁+box.z₂-(c i).2),
   segEnd := fun s e => cornerAt axis (endPair (sideTag axis s) e),
   cellCorner := fun i j => cornerAt axis (i,j),sideSegments := sideSegments axis,
   gauge := face box testCoef 1,gaugeDeleted := ∅}

end
end AlpogeBuckmaster.Translation.CellCalculusLayout
