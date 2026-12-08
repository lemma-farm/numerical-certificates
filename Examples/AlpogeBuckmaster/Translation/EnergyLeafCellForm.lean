import Auxiliary.AssemblyEliminationChecks
import Translation.TreeLeaves

namespace AlpogeBuckmaster.Translation.EnergyLeaf

open NumericalCertificates ComplexNode
open Breakdown.CertCell Assembly CellCalculus

variable {D : CellLayerData k C nE nM} {rows : Fin D.mesh.count → ℕ}

/-- Recover the independent cell matrices in the paper's basis. -/
def decodeCellForms (R : CellCalculusEntry D)
    (enum : ∀ K, CellIndex D.mesh K (R.layouts K) (R.portCount K) k ≃ Fin (rows K))
    (raw : ∀ K, Tensor (CMat (rows K) (rows K))) :
    ∀ K, Matrix (CellVars D R K) (CellVars D R K) ℂ :=
  fun K a b => raw K (pairCoord (enum K a) (enum K b))

def packCellForms (R : CellCalculusEntry D)
    (enum : ∀ K, CellVars D R K ≃ Fin (rows K)) :
    ∀ K, Tensor (CMat (rows K) (rows K)) :=
  fun K => AssemblyElimination.matrixTable (enum K) (R.cellForm K)

@[simp] theorem decodeCellForms_pack (R : CellCalculusEntry D)
    (enum : ∀ K, CellVars D R K ≃ Fin (rows K)) :
    decodeCellForms R enum (packCellForms R enum) = R.cellForm := by
  funext K a b
  change R.cellForm K ((enum K).symm (enum K a)) ((enum K).symm (enum K b)) = _
  simp

def withCellFormTables (R : CellCalculusEntry D)
    (enum : ∀ K, CellVars D R K ≃ Fin (rows K))
    (raw : ∀ K, Tensor (CMat (rows K) (rows K))) : CellCalculusEntry D :=
  { R with cellForm := decodeCellForms R enum raw }

@[simp] theorem withCellFormTables_cellForm (R : CellCalculusEntry D)
    (enum : ∀ K, CellVars D R K ≃ Fin (rows K))
    (raw : ∀ K, Tensor (CMat (rows K) (rows K))) (K : Fin D.mesh.count)
    (a b : CellVars D R K) :
    (withCellFormTables R enum raw).cellForm K a b =
      raw K (pairCoord (enum K a) (enum K b)) := rfl

@[simp] theorem packCellForms_withCellFormTables (R : CellCalculusEntry D)
    (enum : ∀ K, CellVars D R K ≃ Fin (rows K))
    (raw : ∀ K, Tensor (CMat (rows K) (rows K))) :
    packCellForms (withCellFormTables R enum raw) enum = raw := by
  funext K o
  have ho : pairCoord (o 0) (o 1) = o := by
    funext i
    refine Fin.cases rfl (fun j => Fin.cases rfl (fun h => Fin.elim0 h) j) i
  change raw K (pairCoord (enum K ((enum K).symm (o 0))) (enum K ((enum K).symm (o 1)))) = _
  exact congrArg (raw K) ((congrArg₂ pairCoord
    ((enum K).apply_symm_apply (o 0)) ((enum K).apply_symm_apply (o 1))).trans ho)

/-- The cell clause for signed-tree leaves is exactly equality of the decoded matrices. -/
theorem decodeCellForms_eq_iff_treeCellMatches {R : CellCalculusEntry D} {T : TreeEntry D R}
    (d : SignedTree.LeafTables R rows total width nulls)
    (e : SignedTree.LeafLayout T rows total width nulls) :
    decodeCellForms R e.cellRow d.cell = R.cellForm ↔
      ∀ K a b, d.cell K (pairCoord (e.cellRow K a) (e.cellRow K b)) = R.cellForm K a b := by
  constructor
  · intro h K a b
    exact congrFun (congrFun (congrFun h K) a) b
  · intro h
    funext K a b
    exact h K a b

theorem decodeCellForms_of_treeMatches {R : CellCalculusEntry D} {T : TreeEntry D R}
    {d : SignedTree.LeafTables R rows total width nulls}
    {e : SignedTree.LeafLayout T rows total width nulls} (h : d.Matches e) :
    decodeCellForms R e.cellRow d.cell = R.cellForm :=
  (decodeCellForms_eq_iff_treeCellMatches d e).2 h.cell

end AlpogeBuckmaster.Translation.EnergyLeaf
