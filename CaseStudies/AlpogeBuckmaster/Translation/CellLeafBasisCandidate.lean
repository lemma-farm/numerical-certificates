import Translation.CellBasisCandidate
import Translation.CellLeafBasis
import Translation.CellCalculusRecord

namespace AlpogeBuckmaster.Translation.CellLeafBasisCandidate
open NumericalCertificates Breakdown.CertCell CellCalculus
open Breakdown.CellCert.CellAnalysis Breakdown.CellCert.Reduction
noncomputable section

variable {P : TensorTy} {n : ℕ} {D : CellLayerData k C nE nM}

private theorem meshAt {M N : CellMesh} (same : M = N) (K : Fin M.count) :
    let i := K.cast (congrArg CellMesh.count same)
    M.box K = N.box i ∧ M.resolved K = N.resolved i := by
  subst N
  exact ⟨rfl, rfl⟩

/-- Elimination reads the local matrix and the checked basis from the
candidate tensor, using the installed mesh to identify the cell and modes. -/
def energyTables (leaf : CellLeaf.Layout P n) (basis : CellBasisCandidate.Layout P n)
    (w : Tensor P) (hm : D.mesh = CellMesh.decodeMesh leaf.mesh (CellBasisCandidate.meshData basis w))
    (K : Fin D.mesh.count) : AssemblyCellBlocks.CellEnergyTables D K :=
  let count := congrArg CellMesh.count hm
  CellLeaf.energyTables leaf w count K (meshAt hm K).2
    (CellBasisCandidate.tables basis w (K.cast count))

theorem energyTables_match_of_pass (leaf : CellLeaf.Layout P n) (basis : CellBasisCandidate.Layout P n)
    (w : Tensor P) (pass : ∀ xs, (CellBasisCandidate.certificate basis).premise.Mem w xs →
      (CellBasisCandidate.certificate basis).conclusion.Mem w xs)
    (mesh : (CellMesh.certificate basis.mesh).witness) (same : mesh.val = CellBasisCandidate.meshData basis w)
    (hm : D.mesh = CellMesh.decodeMesh leaf.mesh (CellBasisCandidate.meshData basis w))
    (R : CellCalculusEntry D) (K : Fin D.mesh.count)
    (installed : (R.layouts K).bases = canonicalBases (D.mesh.box K))
    (degrees : ∀ ι : D.mesh.resolved K, ((R.layouts K).layout ι.val).degCoef <
      basis.degree (K.cast (congrArg CellMesh.count hm)) + 1) :
    (energyTables leaf basis w hm K).Matches (CellLeaf.withLeaves leaf w (congrArg CellMesh.count hm) R) := by
  let count := congrArg CellMesh.count hm
  let i := K.cast count
  have atBox : D.mesh.box K = CellMesh.decodeBox (CellBasisCandidate.meshData basis w) i := (meshAt hm K).1
  have hbox : IsCellBox (D.mesh.box K) := by
    rw [atBox, ← same]
    exact (CellMesh.isCellMesh_of_witness basis.mesh mesh).box_valid i
  have checked := CellBasisCandidate.checked_of_pass basis w pass mesh same i
  rw [← atBox] at checked
  exact CellLeaf.energyTables_match_of_basis_checks leaf w count R K hbox (meshAt hm K).2
    _ installed degrees checked.1 checked.2

theorem energyTables_match_of_witness (leaf : CellLeaf.Layout P n)
    (basis : CellBasisCandidate.Layout P n) (w : (CellBasisCandidate.certificate basis).witness)
    (mesh : (CellMesh.certificate basis.mesh).witness) (same : mesh.val = CellBasisCandidate.meshData basis w.val)
    (hm : D.mesh = CellMesh.decodeMesh leaf.mesh (CellBasisCandidate.meshData basis w.val))
    (R : CellCalculusEntry D) (K : Fin D.mesh.count)
    (installed : (R.layouts K).bases = canonicalBases (D.mesh.box K))
    (degrees : ∀ ι : D.mesh.resolved K, ((R.layouts K).layout ι.val).degCoef <
      basis.degree (K.cast (congrArg CellMesh.count hm)) + 1) :
    (energyTables leaf basis w.val hm K).Matches
      (CellLeaf.withLeaves leaf w.val (congrArg CellMesh.count hm) R) :=
  energyTables_match_of_pass leaf basis w.val w.property mesh same hm R K installed degrees

end
end AlpogeBuckmaster.Translation.CellLeafBasisCandidate

namespace AlpogeBuckmaster.Translation.CellCalculusRecord.FiniteLayout
open NumericalCertificates Breakdown.CertCell CellCalculus
open Breakdown.CellCert.Reduction EnergyLeaf
noncomputable section

variable {P : TensorTy} {s : RowShift.Layout n} {k : ℕ}

/-- The resolved volume degrees determine the size of both basis matrices. -/
def basisDegree (s : RowShift.Layout n) (K : Fin n) : ℕ :=
  (s.mesh.cells K).resolved.sup (fun ι => ((s.mesh.cells K).degree ι).2)

def basisCandidate (l : FiniteLayout P s k)
    (radial height : (K : Fin n) → TensorMap [P] [BasisCoefficients (basisDegree s K)]) :
    CellBasisCandidate.Layout P n :=
  ⟨s.mesh, l.toLayout.walls, basisDegree s, radial, height⟩

private theorem basisMesh_eq (l : FiniteLayout P s k)
    (radial height : (K : Fin n) → TensorMap [P] [BasisCoefficients (basisDegree s K)])
    (w : Tensor P) :
    CellMesh.decodeMesh l.leaf.mesh (CellBasisCandidate.meshData (l.basisCandidate radial height) w) =
      l.toLayout.mesh w := by
  change CellMesh.decodeMesh s.mesh (project l.toLayout.walls w) = _
  rw [l.toLayout.walls_eq]
  rfl

def energyTables (l : FiniteLayout P s k)
    (radial height : (K : Fin n) → TensorMap [P] [BasisCoefficients (basisDegree s K)])
    (w : Tensor P) (D : CellLayerData k C nE nM) (same : l.toLayout.mesh w = D.mesh)
    (K : Fin D.mesh.count) : AssemblyCellBlocks.CellEnergyTables (l.withCharges w D same) K :=
  CellLeafBasisCandidate.energyTables (D := l.withCharges w D same) l.leaf (l.basisCandidate radial height) w
    (same.symm.trans (l.basisMesh_eq radial height w).symm) K

/-- The native record installs the canonical bases and the same leaf matrices.
The basis residuals therefore suffice for the energy-table agreement. -/
theorem energyTables_match_of_pass (l : FiniteLayout P s k)
    (radial height : (K : Fin n) → TensorMap [P] [BasisCoefficients (basisDegree s K)])
    (w : Tensor P) (D : CellLayerData k C nE nM) (same : l.toLayout.mesh w = D.mesh)
    (pass : ∀ xs, (CellBasisCandidate.certificate (l.basisCandidate radial height)).premise.Mem w xs →
      (CellBasisCandidate.certificate (l.basisCandidate radial height)).conclusion.Mem w xs)
    (row : (RowShift.certificate s).witness) (row_eq : row.val = l.toLayout.rowData w)
    (K : Fin D.mesh.count) :
    (l.energyTables radial height w D same K).Matches (l.decode w D same) := by
  let b := l.basisCandidate radial height
  let Q := l.withCharges w D same
  let R := l.decode w D same
  have hm : Q.mesh = CellMesh.decodeMesh l.leaf.mesh (CellBasisCandidate.meshData b w) :=
    same.symm.trans (l.basisMesh_eq radial height w).symm
  let i : Fin n := K.cast (congrArg CellMesh.count hm)
  let mesh := RowFamily.meshWitness s.rows (RowShift.rowWitness s row)
  have hs : mesh.val = CellBasisCandidate.meshData b w := by
    change RowFamily.meshData s.rows (RowShift.rowData s row.val) = project l.toLayout.walls w
    rw [row_eq, l.toLayout.walls_eq]
  have fields := (l.fields w D same).toPaper_at Q same K
  have geom := CellLeafBasisCandidate.meshAt (M := Q.mesh) same.symm K
  have layouts : R.layouts K = l.toLayout.layouts w i := fields.1
  have atBox : Q.mesh.box K = (l.toLayout.mesh w).box i := geom.1
  have installed : (R.layouts K).bases = canonicalBases (Q.mesh.box K) := by
    calc
      (R.layouts K).bases = (l.toLayout.layouts w i).bases := congrArg CellModeLayouts.bases layouts
      _ = canonicalBases ((l.toLayout.mesh w).box i) := rfl
      _ = _ := congrArg canonicalBases atBox.symm
  have degrees (ι : Q.mesh.resolved K) : ((R.layouts K).layout ι.val).degCoef < b.degree i + 1 := by
    have atModes : Q.mesh.resolved K = (s.mesh.cells i).resolved := geom.2
    have mem := Eq.mp (congrArg (fun modes : Finset CellMesh.Key => ι.val ∈ modes) atModes) ι.property
    calc
      ((R.layouts K).layout ι.val).degCoef = ((s.mesh.cells i).degree ι.val).2 :=
        congrArg (fun L : CellModeLayouts => (L.layout ι.val).degCoef) layouts
      _ < b.degree i + 1 := Nat.lt_succ_of_le (Finset.le_sup (f := fun ι => ((s.mesh.cells i).degree ι).2) mem)
  have replay := CellLeafBasisCandidate.energyTables_match_of_pass l.leaf b w pass mesh hs hm R K installed degrees
  refine ⟨replay.basis, replay.degree, ?_⟩
  intro ι p hp
  have leaves : R.leaves K = CellLeaf.decode l.leaf w i := fields.2.1
  exact (congrArg (fun L => L.localMatrix ι.val p) leaves).trans (replay.localMatrix ι p hp)

end
end AlpogeBuckmaster.Translation.CellCalculusRecord.FiniteLayout
