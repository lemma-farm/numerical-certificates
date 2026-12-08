import Translation.AssemblyEliminationPolynomialProgram
import Translation.AssemblyEliminationScalarProgram

namespace AlpogeBuckmaster.Translation.AssemblyCellBlocks.Packed
open NumericalCertificates RealNode ComplexNode TreeCandidate.Program AssemblyElimination
open Breakdown.CertCell CellCalculus CellCalculusRecord Assembly
open TreeCandidate.Packed (fieldOffset)
open private coefficientCoord from Translation.AssemblyCellBlocks
open private fields cellTables from Translation.AssemblyCellBlockPack
open private start staticTable from Translation.AssemblyEliminationScalarProgram
open private gateC gateC_eq from Auxiliary.TreeGaugeKernel
open private sum_cons from Auxiliary.EnergyLeafLowSlots
noncomputable section

abbrev PolynomialTable (modes vars d : ℕ) : TensorTy :=
  ⟨.complex,[modes,vars,12,d+1,d+1]⟩

def polynomialComponent (mode : Fin modes) (var : Fin vars) (slot : Fin 12) :
    Values (PolynomialTable modes vars d) (PolyTensor d) :=
  tensorMap [w] =>
    letTensor c : PolyTensor d := ∑ᵀ (i,j) over [w[a,b,t,i,j] as z] =>
      δ[a,.integer mode.val]*δ[b,.integer var.val]*δ[t,.integer slot.val]*z;
    yieldTensors [c]

theorem polynomialComponent_at (w : Tensor (PolynomialTable modes vars d))
    (mode : Fin modes) (var : Fin vars) (slot : Fin 12) (i j : Fin (d+1)) :
    TreeCandidate.Program.read (polynomialComponent mode var slot) w (pairCoord i j) =
      w (coefficientCoord mode var slot i j) := by
  change (∑ u : Coord [modes,vars,12,d+1,d+1],
    gateC (u 0) mode * gateC (u 1) var * gateC (u 2) slot * w u *
      gateC i (u 3) * gateC j (u 4)) = _
  rw [sum_cons]
  simp_rw [sum_cons (a := vars) (s := [12,d+1,d+1]),
    sum_cons (a := 12) (s := [d+1,d+1]), sumMatrix]
  change (∑ a : Fin modes, ∑ b : Fin vars, ∑ t : Fin 12, ∑ x : Fin (d+1), ∑ y : Fin (d+1),
    gateC a mode * gateC b var * gateC t slot * w (coefficientCoord a b t x y) *
      gateC i x * gateC j y) = _
  simp [gateC_eq, mul_ite, ite_mul]

private def zeroPoly : Values P (PolyTensor d) :=
  tensorMap [_w] =>
    letTensor z : PolyTensor d := ∑ᵀ (i,j) over [] => Expr.pair 0 0;
    yieldTensors [z]

/-- Select the polynomial for one label and one slot. The dictionary's zero
extension is implemented by a zero tensor at an absent label. -/
def polynomialView (a : CellAxes) (data : Values P (PolynomialTable (Fintype.card a.modes) vars d))
    (ι : Label) (var : Fin vars) (slot : Fin 12) : Values P (PolyTensor d) :=
  if h : ι ∈ a.modes then data.pipeMaps (polynomialComponent (a.modeIndex ⟨ι,h⟩) var slot)
  else zeroPoly

theorem polynomialView_at (a : CellAxes) (data : Values P (PolynomialTable (Fintype.card a.modes) vars d))
    (ι : Label) (var : Fin vars) (slot : Fin 12) (w : Tensor P) (i j : Fin (d+1)) :
    TreeCandidate.Program.read (polynomialView a data ι var slot) w (pairCoord i j) =
      coefficients a (TreeCandidate.Program.read data w) ι var slot i j := by
  by_cases h : ι ∈ a.modes
  · rw [polynomialView, dite_eq_left h, read_pipeMaps]
    unfold coefficients
    rw [CellAxes.lookup_of_mem _ _ _ h]
    exact polynomialComponent_at _ _ _ _ _ _
  · rw [polynomialView, dite_eq_right h, coefficients_of_not_mem a _ ι h]
    rfl

inductive BandSource where
  | potential
  | pairing
  | rowMap

private def BandSource.field : BandSource → ℕ
  | .potential => 7
  | .pairing => 8
  | .rowMap => 9

private def BandSource.read (src : BandSource) (a : CellAxes) (w : a.Tables) :
    Tensor (PolynomialTable (Fintype.card a.modes) a.vars a.degree) :=
  match src with
  | .potential => w.potentialSource
  | .pairing => w.pairingSource
  | .rowMap => w.bandMap

def CellPlan.bandSourceView (p : CellPlan n) (v : p.Inputs P vars k) (K : Fin n)
    (src : BandSource) (ι : Label) (u : Fin (vars K)) (j : Fin 12) :
    Values P (PolyTensor (p.degree K)) :=
  let a := p.cell vars K
  let offset := fieldOffset (start p vars K) (fields a) src.field
  polynomialView a (v.blocks.pipeMaps (polynomialBlock offset)) ι u j

def CellPlan.rowBandView (p : CellPlan n) (v : p.Inputs P vars k) (K : Fin n)
    (ι : Label) (u : Fin (p.rows K)) (j : Fin 12) : Values P (PolyTensor (p.degree K)) :=
  let a := p.cell vars K
  let offset := fieldOffset (start p vars K) (fields a) 10
  polynomialView a (v.blocks.pipeMaps (polynomialBlock offset)) ι u j

section
variable {shift : RowShift.Layout n} (l : FiniteLayout P shift k) (w : Tensor P)
    (D : CellLayerData k C e m) (same : l.toLayout.mesh w = D.mesh)
    (p : CellPlan n) (v : p.Inputs P l.rowCount k) (K : Fin D.mesh.count)

theorem CellPlan.bandSourceView_at (src : BandSource) (ι : Label)
    (u : Fin (l.rowCount (K.cast (congrArg CellMesh.count same).symm))) (j : Fin 12)
    (i h : Fin (p.degree (K.cast (congrArg CellMesh.count same).symm) + 1)) :
    TreeCandidate.Program.read (p.bandSourceView v (K.cast (congrArg CellMesh.count same).symm) src ι u j)
      w (pairCoord i h) =
      coefficients ((p.axes l w D same).cell K)
        (src.read ((p.axes l w D same).cell K) (v.blockTables l w D same K)) ι u j i h := by
  let index : Fin n := K.cast (congrArg CellMesh.count same).symm
  let a := p.cell l.rowCount index
  refine (polynomialView_at _ _ _ _ _ _ _ _).trans ?_
  have eq := congrArg (fun z : a.Tables => coefficients a (src.read a z) ι u j i h)
    (v.blockTables_static l w D same K)
  refine Eq.trans ?_ eq.symm
  have raw : TreeCandidate.Program.read (v.blocks.pipeMaps
      (polynomialBlock (fieldOffset (start p l.rowCount index) (fields a) src.field))) w =
      src.read a (staticTable p v w index) := by
    rw [read_pipeMaps]
    cases src <;> rfl
  exact congrArg (fun z => coefficients a z ι u j i h) raw

theorem CellPlan.rowBandView_at (ι : Label)
    (u : Fin (p.rows (K.cast (congrArg CellMesh.count same).symm))) (j : Fin 12)
    (i h : Fin (p.degree (K.cast (congrArg CellMesh.count same).symm) + 1)) :
    TreeCandidate.Program.read (p.rowBandView v (K.cast (congrArg CellMesh.count same).symm) ι u j)
      w (pairCoord i h) =
      (bandFields (p.axes l w D same) (v.blockTables l w D same) K).row u ι j i h := by
  let index : Fin n := K.cast (congrArg CellMesh.count same).symm
  let a := p.cell l.rowCount index
  refine (polynomialView_at _ _ _ _ _ _ _ _).trans ?_
  have eq := congrArg (fun z : a.Tables => coefficients a z.rowBand ι u j i h)
    (v.blockTables_static l w D same K)
  refine Eq.trans ?_ eq.symm
  exact congrArg (fun z => coefficients a z ι u j i h)
    (read_pipeMaps v.blocks (polynomialBlock (fieldOffset (start p l.rowCount index) (fields a) 10)) w)

end

end
end AlpogeBuckmaster.Translation.AssemblyCellBlocks.Packed
