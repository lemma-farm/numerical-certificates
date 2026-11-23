import Certificate.CompactRegion

namespace AlpogeBuckmaster.Translation.ProfileField
open NumericalCertificates RealNode ProfileKey

def Member.meshLayout : Member → MeshLayout
  | .nonaxis g .. | .axis g .. => g

/-- Static radial cutoff indices in the two active splines of a representative. -/
structure CompactMember where
  rep : Member
  firstCut : Fin rep.meshLayout.radialT.cells
  secondCut : Fin rep.meshLayout.polarT.cells

def Member.axisWidth : Member → ℕ
  | .nonaxis .. => 0
  | .axis .. => 2

def CompactMember.check (r : CompactMember) (offset : ℕ) (edge : Fin m)
    (fits : offset+r.rep.width ≤ m) : Region (Vec m) [R0] :=
  let g := r.rep.meshLayout
  let n := (JetSpline.Data g.radialT g.radialX).shape.head!
  let p := (JetSpline.Data g.polarT g.polarX).shape.head!
  have width : r.rep.width = n+p+r.rep.axisWidth := by
    obtain ⟨rep,a,b⟩ := r
    cases rep <;> rfl
  have enough : offset+(n+p+r.rep.axisWidth) ≤ m := width ▸ fits
  let first := JetSpline.compactAt g.radialT g.radialX r.firstCut offset edge (by omega)
  let second := JetSpline.compactAt g.polarT g.polarX r.secondCut (offset+n) edge (by omega)
  let axis : Region (Vec m) [R0] := ⟨[[r.rep.axisWidth]],tensorMap [w,ε] =>
    letTensor zeros : Vec r.rep.axisWidth := JetSpline.zeroBlock (offset+n+p) w ε;
    yieldTensors [zeros]⟩
  Region.inter first.conclusion (Region.inter second.conclusion axis)

def compactChecks (edge : Fin m) (offset : ℕ) (rs : List CompactMember)
    (fits : offset+((rs.map CompactMember.rep).map Member.width).sum ≤ m) : Region (Vec m) [R0] :=
  match rs with
  | [] => ⟨[],tensorMap [_w,_ε] => yieldTensors []⟩
  | r :: tail =>
    have size : offset+(r.rep.width+((tail.map CompactMember.rep).map Member.width).sum) ≤ m := fits
    Region.inter (r.check offset edge (by omega))
      (compactChecks edge (offset+r.rep.width) tail (by omega))

/-- The field keeps its original layout. The common edge slot can be a radial
knot in any component. The upper bound also applies to an empty field. -/
def compactField (c : Chart) (rs : List CompactMember)
    (edge : Fin (Data c (rs.map CompactMember.rep)).shape.head!) :
    Certificate (Data c (rs.map CompactMember.rep)) [R0] where
  premise := (certificate c (rs.map CompactMember.rep)).premise
  conclusion :=
    let cap : Region (Data c (rs.map CompactMember.rep)) [R0] := ⟨[[]],tensorMap [w,_ε] =>
      letTensor e : R0 := ShiftEnclosure.readAt w edge.val;
      letTensor below : R0 := ∑ᵀ over [e] => 1-e;
      yieldTensors [below]⟩
    Region.inter (certificate c (rs.map CompactMember.rep)).conclusion
      (Region.inter cap (compactChecks edge (common c) rs le_rfl))

end AlpogeBuckmaster.Translation.ProfileField
