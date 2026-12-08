import Translation.TreeGauge

namespace AlpogeBuckmaster.Translation.TreeGauge
open NumericalCertificates RealNode ComplexNode
open Breakdown.CertCell Breakdown.CellCert.CellCoordinates
noncomputable section

private theorem dir_zero (G : GaugeKey.GaugeKeyValues) (label : ℤ × ℤ) (key : SkeletonKey)
    (c : Fin G.count) (h : pressureZero key ≠ true) : G.dir c label key = 0 := by
  cases key <;> simp_all [pressureZero,GaugeKey.GaugeKeyValues.dir,GaugeKey.GaugeKeyValues.dirReal]

/-- Gauge directions for a finite set of addresses. The only nonzero branch
uses the zero-mode pressure row and its computed polynomial moments. -/
def keyDirectionTable (G : GaugeKey.GaugeKeyValues) (key : Fin size → (ℤ × ℤ) × SkeletonKey) :
    Tensor (CMat size G.count) :=
  let pressure := pressureDirections G (fun i => (key i).1) (fun i => PressureFace.ofKey (key i).2)
  fun u => if pressureZero (key (u 0)).2 then (pressure u : ℂ) else 0

theorem keyDirectionTable_at (G : GaugeKey.GaugeKeyValues) (key : Fin size → (ℤ × ℤ) × SkeletonKey)
    (r : Fin size) (c : Fin G.count) :
    keyDirectionTable G key (pairCoord r c) = G.dir c (key r).1 (key r).2 := by
  change (if pressureZero (key r).2 then
    (pressureDirections G (fun i => (key i).1) (fun i => PressureFace.ofKey (key i).2) (pairCoord r c) : ℂ)
    else 0) = _
  by_cases h : pressureZero (key r).2 = true
  · rw [ite_eq_left h,pressureDirection_eq]
    rw [PressureFace.ofKey_key _ h]
    rfl
  · rw [ite_eq_right h,dir_zero G _ _ c h]

variable {k : ℕ} {C : Type} {nE nM : ℕ} {D : CellLayerData k C nE nM}
    {R : CellCalculus.CellCalculusEntry D} {T : TreeEntry D R}
    {rows variableRows : Fin D.mesh.count → ℕ} {slaved : ℕ}

private def cellAddress (K : Fin D.mesh.count) : CellRow R K → (ℤ × ℤ) × SkeletonKey
  | .inl (.inl v) => (v.1.1,rowKey R ⟨K,v⟩)
  | _ => (0,.private_)

/-- Use one gauge direction program for the cells and slaved keys. Construct
the deleted coordinate mask from the same prescribed key dictionary IDs. -/
def kernelTables (a : Codes T.gauge.count keys) (e : KernelLayout T rows variableRows slaved)
    (id : ∀ K, Fin (variableRows K) → Fin keys)
    (cell : ∀ K, Tensor (CMat (rows K) (rows K)))
    (row : ∀ K, Tensor (CMat (variableRows K) slaved)) : KernelTables T rows variableRows slaved where
  cell := cell
  direction K := keyDirectionTable T.gauge (cellAddress K ∘ (e.cellRow K).symm)
  rowVec := row
  skeletonDirection := keyDirectionTable T.gauge (fun i =>
    (T.skelKey (e.slavedRow.symm i)).getD (0,.private_))
  deleted := deletedFlags a e id

/-- Only the actual cell and row matrices need entrywise links. The gauge
direction and mask links follow from the pressure evaluation and key IDs. -/
theorem kernelTables_matches (a : Codes T.gauge.count keys) (e : KernelLayout T rows variableRows slaved)
    (id : ∀ K, Fin (variableRows K) → Fin keys) (dictionary : Fin keys → SkeletonKey)
    (m : CodesMatch T.gauge a dictionary) (unique : Function.Injective dictionary)
    (key : ∀ K d, dictionary (id K (e.variableRow K d)) = rowKey R ⟨K,d⟩)
    (cell : ∀ K, Tensor (CMat (rows K) (rows K)))
    (row : ∀ K, Tensor (CMat (variableRows K) slaved))
    (rowVec : ∀ K, CellVariable R K → T.Slaved → ℂ)
    (cellMatch : ∀ K x y, cell K (pairCoord (e.cellRow K x) (e.cellRow K y)) = R.cellForm K x y)
    (rowMatch : ∀ K x y, row K (pairCoord (e.variableRow K x) (e.slavedRow y)) = rowVec K x y) :
    (kernelTables a e id cell row).Matches e rowVec := by
  refine ⟨cellMatch,?_,rowMatch,?_,deletedFlags_matches a e id dictionary m unique key⟩
  · intro K x c
    change keyDirectionTable T.gauge (cellAddress K ∘ (e.cellRow K).symm) (pairCoord (e.cellRow K x) c) = _
    rw [keyDirectionTable_at,Function.comp_apply,(e.cellRow K).symm_apply_apply]
    rcases x with (_|_) | _ <;> rfl
  · intro x ι sk c _ _ hx
    change keyDirectionTable T.gauge (fun i => (T.skelKey (e.slavedRow.symm i)).getD (0,.private_))
      (pairCoord (e.slavedRow x) c) = _
    rw [keyDirectionTable_at]
    simp only [Equiv.symm_apply_apply,hx,Option.getD_some]

end
end AlpogeBuckmaster.Translation.TreeGauge
