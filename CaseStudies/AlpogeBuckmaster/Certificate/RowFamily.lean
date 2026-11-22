import Certificate.CellMesh

namespace AlpogeBuckmaster.Translation.RowFamily
open NumericalCertificates RealNode ComplexNode
open TensorMap (pipeMaps pairMaps)

/-- One representative of a pair of opposite tested labels on this cell.
Both members use the same weight, coefficient block and count. -/
structure Block (n : ℕ) where
  cell : Fin n
  label : CellMesh.Key
  tests : ℕ
  degree : ℕ

def Block.width (b : Block n) := 1 + b.tests*3*(b.degree+1)*(b.degree+1)

structure Layout (n : ℕ) where
  mesh : CellMesh.Layout n
  azimuthOrder : ℕ
  blocks : List (Block n)

def Block.represents (b : Block n) (i : Fin n) (k : CellMesh.Key) : Prop :=
  b.cell = i ∧ (b.label = k ∨ -b.label = k)

instance (b : Block n) (i k) : Decidable (b.represents i k) := by unfold Block.represents; infer_instance

def Layout.valid (s : Layout n) : Prop :=
  0 < s.azimuthOrder ∧
    (∀ b ∈ s.blocks, b.label ∈ (s.mesh.cells b.cell).tested) ∧
    (∀ i, ∀ k ∈ (s.mesh.cells i).tested, ∃ b ∈ s.blocks, b.represents i k) ∧
    s.blocks.Pairwise (fun b c => ¬b.represents c.cell c.label)

instance (s : Layout n) : Decidable s.valid := by unfold Layout.valid; infer_instance

/-- Mesh walls first, then the common weight cap, followed by one weight and
one complex coefficient table per block. -/
abbrev Data (s : Layout n) := CVec (4*n+1+(s.blocks.map Block.width).sum)
abbrev Tests (s : Layout n) := [R0,R0,R0,CVec ((s.blocks.map Block.tests).sum)]

def takePrefix (v : Slot Γ (CVec m)) : Step Γ (CVec k) := ∑ᵀ (i) over [v[i]] => v

def meshSelect (s : Layout n) : TensorMap (Data s :: Tests s) [CellMesh.Data n,R0] :=
  tensorMap [w,ε,_r,_z,_v] =>
    letTensor walls : CellMesh.Data n := takePrefix w;
    yieldTensors [walls,ε]

def meshChecks (s : Layout n) : Region (Data s) (Tests s) :=
  let c := (CellMesh.certificate s.mesh).conclusion
  ⟨c.shapes,pipeMaps (meshSelect s) c.residuals⟩

def blockArgs (s : Layout n) (b : Block n) (offset : ℕ) :
    TensorMap (Data s :: Tests s) (CellRows.Inputs b.tests b.degree) :=
  tensorMap [w,ε,r,z,v] =>
    letTensor a : CellRows.Coeff b.tests b.degree :=
      CellRows.coefficientsAt b.tests b.degree (offset+1) w;
    letTensor lo : R0 := CellRows.endpoint w (CellMesh.wall b.cell 0);
    letTensor hi : R0 := CellRows.endpoint w (CellMesh.wall b.cell 1);
    letTensor bottom : R0 := CellRows.endpoint w (CellMesh.wall b.cell 2);
    letTensor top : R0 := CellRows.endpoint w (CellMesh.wall b.cell 3);
    letTensor x : CVec b.tests := takePrefix v;
    yieldTensors [a,lo,hi,bottom,top,ε,r,z,x]

def weightChecks (s : Layout n) (offset : ℕ) : Region (Data s) (Tests s) :=
  ⟨[[],[]],tensorMap [w,ε,_r,_z,_v] =>
    letTensor weight : R0 := CellRows.endpoint w offset;
    letTensor cap : R0 := CellRows.endpoint w (4*n);
    letTensor margin : R0 := ∑ᵀ over [weight,cap,ε] => cap-weight+ε;
    yieldTensors [weight,margin]⟩

/-- At the self-opposite label every coefficient must be real. -/
def realityCheck (b : Block n) : TensorMap (CellRows.Inputs b.tests b.degree) [R0] :=
  if b.label = 0 then
    tensorMap [a,_lo,_hi,_bottom,_top,ε,_r,_z,_v] =>
      letTensor errorSq : R0 := ∑ᵀ over [a[t,c,i,j]] => a.im^2;
      letTensor realAtZero : R0 := ∑ᵀ over [errorSq,ε] => ε-errorSq;
      yieldTensors [realAtZero]
  else
    tensorMap [_a,_lo,_hi,_bottom,_top,ε,_r,_z,_v] => yieldTensors [ε]

def blockChecks (s : Layout n) (b : Block n) (offset : ℕ) : Region (Data s) (Tests s) :=
  let args := blockArgs s b offset
  let field := CellRows.fieldChecks b.tests b.degree (b.label.1 * (s.azimuthOrder : ℤ)) (s.mesh.cells b.cell).axis
  let polys := pipeMaps args (pairMaps field (pairMaps (CellRows.gramCheck b.tests b.degree) (realityCheck b)))
  (weightChecks s offset).inter ⟨[[],[],[],[],[b.tests],[b.tests],[b.tests],[],[]],polys⟩

def blocksFrom (s : Layout n) (offset : ℕ) : List (Block n) → Region (Data s) (Tests s)
  | [] => ⟨[],tensorMap [_w,_ε,_r,_z,_v] => yieldTensors []⟩
  | b :: bs => (blockChecks s b offset).inter (blocksFrom s (offset+b.width) bs)

def layoutCheck (s : Layout n) : Region (Data s) (Tests s) :=
  ⟨[[]],tensorMap [_w,_ε,_r,_z,_v] =>
    letTensor valid : R0 := ∑ᵀ over [] => Expr.toReal (.integer (if s.valid then 1 else 0));
    yieldTensors [valid]⟩

/-- A single candidate for all tested labels on all cells. Every block reads
the mesh's own four endpoints and the same upper bound on row weights. -/
def certificate (s : Layout n) : Certificate (Data s) (Tests s) where
  premise := ⟨[[]],tensorMap [_w,ε,_r,_z,_v] => yieldTensors [ε]⟩
  conclusion := (meshChecks s).inter ((layoutCheck s).inter (blocksFrom s (4*n+1) s.blocks))

end AlpogeBuckmaster.Translation.RowFamily
