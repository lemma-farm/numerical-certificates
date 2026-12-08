import Certificate.TreeCandidatePack
import Translation.TreeCandidate

namespace AlpogeBuckmaster.Translation.TreeCandidate.Packed
open NumericalCertificates RealNode ComplexNode SignedTree Breakdown.CertCell
noncomputable section

variable {D : CellLayerData k C nE nM} {R : CellCalculus.CellCalculusEntry D}

structure ComplexCodes (n neg : ℕ) where
  pivots : Fin n → ℤ
  realIndex : Fin n → ℤ
  imagIndex : Fin n → ℤ
  placeRe : Fin neg → ℤ
  placeIm : Fin neg → ℤ

inductive NodeCodes where
  | real (pos : ℕ)
  | complex (n pos neg : ℕ) (codes : ComplexCodes n neg)

def NodeCodes.shape : NodeCodes → NodeShape
  | .real pos => .real pos
  | .complex n pos neg _ => .complex n pos neg

/-- The discrete fields are part of the finite description. Integer codes
retain their signed values, so a topology or coordinate test sees invalid IDs. -/
structure Codes (s : Layout R) where
  parent : Fin s.nodes → ℤ
  leafOwner : Fin s.leaves → ℤ
  columnOwner : Fin s.columns → ℤ
  pivots : Fin s.nodes → Fin s.width → ℤ
  gauge : TreeGauge.Codes s.gaugeClasses s.keys
  ends : Fin s.endpoints → GaugeEndpoint s.gaugeClasses s.keys
  node : Fin s.nodes → NodeCodes

def sharedFields (s : Layout R) : List ℕ :=
  treeFields s.embeddingRows s.slaved s.free s.nulls s.nodes s.columns

def width (s : Layout R) (c : Codes s) : ℕ :=
  size (sharedFields s) s.width (NodeCodes.shape ∘ c.node)

abbrev Data (s : Layout R) (c : Codes s) := CVec (width s c)

private def read (m : TensorMap [P] [A]) (w : Tensor P) : Tensor A :=
  (m.eval (.cons w .nil)).get .here

def embeddingMap (s : Layout R) (c : Codes s) : TensorMap [Data s c] [CMat s.embeddingRows s.width] :=
  complexMatrix (fieldOffset 0 (sharedFields s) 0)

def globalMap (s : Layout R) (c : Codes s) : TensorMap [Data s c] [Mat s.width s.width] :=
  realMatrix (fieldOffset 0 (sharedFields s) 1)

def nullMap (s : Layout R) (c : Codes s) : TensorMap [Data s c] [Forms s.nulls s.width] :=
  realForms (fieldOffset 0 (sharedFields s) 2)

def freeMapMap (s : Layout R) (c : Codes s) : TensorMap [Data s c] [Mat s.slaved s.free] :=
  realMatrix (fieldOffset 0 (sharedFields s) 3)

def parentMap (s : Layout R) (c : Codes s) : TensorMap [Data s c] [Flags s.nodes] :=
  intVector c.parent

def leafOwnerMap (s : Layout R) (c : Codes s) : TensorMap [Data s c] [Flags s.leaves] :=
  intVector c.leafOwner

def columnOwnerMap (s : Layout R) (c : Codes s) : TensorMap [Data s c] [Flags s.columns] :=
  intVector c.columnOwner

def pivotMap (s : Layout R) (c : Codes s) : TensorMap [Data s c] [PivotFlags s.nodes s.width] :=
  intMatrix c.pivots

def slackMap (s : Layout R) (c : Codes s) : TensorMap [Data s c] [Mat s.nodes s.width] :=
  realMatrix (fieldOffset 0 (sharedFields s) 4)

def columnsMap (s : Layout R) (c : Codes s) : TensorMap [Data s c] [Mat s.width s.columns] :=
  realMatrix (fieldOffset 0 (sharedFields s) 5)

def frontMap (s : Layout R) (c : Codes s) : TensorMap [Data s c] [Forms s.nodes s.width] :=
  realForms (fieldOffset 0 (sharedFields s) 6)

/-- The assembled tree and the row certificate read their common embedding,
global form, pivot and front data from these fixed projections. -/
def tables (s : Layout R) (c : Codes s) (w : Tensor (Data s c)) : Tables s :=
  { embedding := read (embeddingMap s c) w
    global := read (globalMap s c) w
    null := read (nullMap s c) w
    freeMap := read (freeMapMap s c) w
    parent := read (parentMap s c) w
    leafOwner := read (leafOwnerMap s c) w
    columnOwner := read (columnOwnerMap s c) w
    pivots := read (pivotMap s c) w
    slack := read (slackMap s c) w
    columns := read (columnsMap s c) w
    front := read (frontMap s c) w
    gauge := c.gauge
    ends := c.ends }

private def realNode (w : Tensor (CVec total)) (offset pos : ℕ) : RealNode.NodeTables n pos cols :=
  let atField := fieldOffset offset ((NodeShape.real pos).fields n)
  { input := read (realMatrix (atField 0)) w
    base := read (realMatrix (atField 1)) w
    E := read (realMatrix (atField 2)) w
    F := read (realMatrix (atField 3)) w
    pivotValue := read (realVector (atField 4)) w
    weight := read (realVector (atField 5)) w
    radius := read (realVector (atField 6)) w
    plusCols := read (realMatrix (atField 7)) w
    assembled := fun _ => 0
    front := fun _ => 0
    pivots := fun _ => 0
    treeSlack := fun _ => 0
    minusCols := fun _ => 0 }

private def complexNode (w : Tensor (CVec total)) (offset : ℕ) (c : ComplexCodes n neg) :
    ComplexNode.EnclosureTables n pos neg vars :=
  let atField := fieldOffset offset ((NodeShape.complex n pos neg).fields vars)
  { row :=
      { input := read (complexMatrix (atField 0)) w
        base := read (complexMatrix (atField 1)) w
        E := read (realMatrix (atField 2)) w
        F := read (realMatrix (atField 3)) w
        pivotValue := read (realVector (atField 4)) w
        weight := read (realVector (atField 5)) w
        radius := read (realVector (atField 6)) w
        plusCols := read (complexMatrix (atField 7)) w
        minusCols := read (complexMatrix (atField 8)) w
        pivots := read (intVector c.pivots) w }
    realIndex := read (intVector c.realIndex) w
    imagIndex := read (intVector c.imagIndex) w
    imagSign := read (realVector (atField 9)) w
    factor := read (realScalar (atField 10)) w (fun i => Fin.elim0 i)
    assembled := fun _ => 0
    front := fun _ => 0
    treePivot := fun _ => 0
    treeSlack := fun _ => 0 }

/-- Only independent enclosure fields occupy node slots. Before evaluation,
the existing node assembler supplies fronts, pivots, slack, and assembled forms
from the shared tables. -/
def choices (s : Layout R) (c : Codes s) (w : Tensor (Data s c)) (ν : Fin s.nodes) :
    NodeChoice s.width s.columns :=
  let offset := nodeOffset (sharedFields s) s.width (NodeCodes.shape ∘ c.node) ν
  match c.node ν with
  | .real pos => .real (realNode w offset pos)
  | .complex _ pos _ codes => .complex (pos := pos) (complexNode w offset codes)
      (read (intVector codes.placeRe) w) (read (intVector codes.placeIm) w)

def entry (s : Layout R) (c : Codes s) (w : Tensor (Data s c)) : TreeEntry D R :=
  decode s (tables s c w)

/-- All tree residuals use one candidate. The leaf evaluator reads cell and
credit matrices from `R` in the native row coordinates of `s`. -/
abbrev Checks (s : Layout R) (c : Codes s) (w : Tensor (Data s c)) : Prop :=
  TreeCandidate.Checks s (tables s c w) (choices s c w)

theorem conditions_of_checks (s : Layout R) (c : Codes s) (w : Tensor (Data s c))
    (pass : Checks s c w) : TreeConditionsGiven D R (entry s c w) :=
  TreeCandidate.conditions_of_checks s (tables s c w) (choices s c w) pass

end
end AlpogeBuckmaster.Translation.TreeCandidate.Packed
