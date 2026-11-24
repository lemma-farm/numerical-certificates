import Translation.AssemblyPotentialNativeMomentViews
import Translation.AssemblyPotentialNativeMomentProgram
import Translation.AssemblyPotentialNativeMomentChecks
import Translation.AssemblyPotentialNativeGramProjections
import Translation.AssemblyGammaNativeRangeComplete
import Translation.AssemblyGammaNativeRangeInstalled

namespace AlpogeBuckmaster.Translation.AssemblyPotential

open NumericalCertificates RealNode ComplexNode
open Breakdown.CertCell CellCalculus Assembly
open AssemblyCellBlocks.Packed CellCalculusRecord AssemblyGamma
open AssemblyRows (WeakMargins)
open private sourceBasis from Translation.AssemblyPotentialSource
open TreeCandidate.Program
open TreeGaugePhysical (Queries)
open CellReduction (SharedRows)
open private staticMode from Translation.AssemblyPotentialNativeMomentViews
open private normalRegions from Translation.AssemblyPotentialNativeMomentProgram
open private member_of_fold from Auxiliary.CellMesh
open private wallArgs from Translation.AssemblyPotentialNativeNormal
open private box_at from Translation.AssemblyPotentialNativeCharges
noncomputable section
set_option maxRecDepth 2600
set_option maxHeartbeats 1500000

variable {shift : RowShift.Layout n} {l : FiniteLayout P shift k} {p : CellPlan n}
    {a : p.Inputs P l.rowCount k} (m : PotentialMomentLayout l a)
    {t : TreeCandidate.Static.Plan l} (rows : TreeRowNative.Plan t)
    (tree : Values P t.Data) (w : Tensor P) (D : CellLayerData k U e m₀)
    (same : l.toLayout.mesh w = D.mesh) (keys : t.KeyValues)
    (src : TreeRowNative.Sources rows P) (q : Queries P l.embeddingCount terms t.keys)

local notation "A₀" => p.axes l w D same
local notation "Q₀" => AssemblyCouplingPacked.decode (a.couplingLayout l w D same) w
local notation "V₀" => m.views w D same
local notation "S₀" => nativeRangeFromPlan t tree w D same keys rows src q
local notation "idx" K => Fin.cast (Eq.symm (congrArg CellMesh.count same)) K
local notation "W₀" => TreeRowConditions.decodeRows (t.realize w D same keys)
  (TreeCandidate.Packed.tables (t.realize w D same keys) (t.codes w D same keys) (read tree w))
  (rows.decode w D same src w keys
    (TreeCandidate.Packed.tables (t.realize w D same keys) (t.codes w D same keys) (read tree w)))

/-- Use the same finite range table and coupling scalars as the other entry replays. -/
def PotentialMomentLayout.operands : MomentOperands V₀ (S₀).width where
  walls K := l.toLayout.endpoints (idx K)
  axis K := (shift.mesh.cells (idx K)).axis
  port K := m.portMatrix (idx K)
  kept K := m.keptMatrix (idx K)
  groupBalance K g := m.groupBalance (idx K) g
  invBalance K ι j := m.invBalance (idx K) (staticMode l w D same K ι) j
  range K := (S₀).matrix K

local notation "M₀" => m.operands rows tree w D same keys src q

private theorem keptMatrix_eq (K : Fin D.mesh.count) :
    m.keptMatrix (idx K) = Packed.keptMatrix A₀ ((p.width_axes l w D same).symm ▸ a.blocks) K := by
  rcases D with ⟨cert,pieces,bounds,given,hess,labels,order,mesh,weights,model,errors,
    charges,pins,actuators,coercivity,form,pinWeight⟩
  change l.toLayout.mesh w = mesh at same
  subst mesh
  rfl

/-- The projections for the residuals are the actual tables on the current parent. -/
theorem PotentialMomentLayout.operands_match
    (actuator : Fin D.mesh.count → ℕ → ℝ → Breakdown.Space → Breakdown.Space)
    (axis : ∀ K : Fin D.mesh.count, (shift.mesh.cells (idx K)).axis = decide ((D.mesh.box K).r₁ = 0))
    (range : (S₀).Matches w) :
    (M₀).Matches w
      (AssemblyCellBlocks.decodeAssembly A₀ (a.blockTables l w D same) actuator)
      W₀ (S₀).columns := by
  let coupling := a.couplingLayout l w D same
  refine ⟨?_,axis,?_,?_,?_,?_,?_⟩
  · intro K
    change (l.toLayout.endpoints (idx K)).eval (.cons w .nil) = wallArgs (D.mesh.box K)
    rw [l.toLayout.endpoints_eq]
    exact congrArg wallArgs (box_at same K)
  · intro K
    exact Packed.portMatrix_eval coupling w K
  · intro K
    have h := congrArg (fun f : Values P (CMat (l.rowCount (idx K)) (l.rowCount (idx K))) =>
      f.eval (.cons w .nil)) (keptMatrix_eq m w D same K)
    exact h.trans (Packed.keptMatrix_eval A₀ _ _ w actuator K)
  · intro K g
    exact Packed.groupBalanceMap_at coupling w K g
  · intro K ι j
    exact Packed.invBalanceMap_at coupling w K ι.val j
  · intro K
    apply rangeTable_of_entries W₀ K ((A₀).var K) ((S₀).columns K)
    intro i j
    have sameRow := congrArg (fun e =>
      read ((S₀).matrix K) w (pairCoord (e i) ((S₀).columns K j)))
      (nativePaperRow_eq w D same K)
    exact sameRow.symm.trans (range K i j)

private theorem keptTest_eq (K : Fin D.mesh.count) :
    (M₀).keptCertificate K =
      restrictedGramCertificate _ _ (nativeRangeOn rows tree q (idx K)) (m.keptResidual (idx K)) := by
  rcases D with ⟨cert,pieces,bounds,given,hess,labels,order,mesh,weights,model,errors,
    charges,pins,actuators,coercivity,form,pinWeight⟩
  change l.toLayout.mesh w = mesh at same
  subst mesh
  rfl

private theorem portTest_eq (K : Fin D.mesh.count) :
    (M₀).portCertificate K =
      restrictedGramCertificate _ _ (nativeRangeOn rows tree q (idx K)) (m.portResidual (idx K)) := by
  rcases D with ⟨cert,pieces,bounds,given,hess,labels,order,mesh,weights,model,errors,
    charges,pins,actuators,coercivity,form,pinWeight⟩
  change l.toLayout.mesh w = mesh at same
  subst mesh
  rfl

variable (pass : ∀ c : Σ ts, Certificate P ts, c ∈ m.momentRows rows tree q →
    IncludedAt w c.2.premise c.2.conclusion)

include pass

theorem PotentialMomentLayout.keptPass (K : Fin D.mesh.count) :
    IncludedAt w ((M₀).keptCertificate K).premise ((M₀).keptCertificate K).conclusion := by
  rw [keptTest_eq]
  apply pass ⟨_, restrictedGramCertificate _ _ (nativeRangeOn rows tree q (idx K))
    (m.keptResidual (idx K))⟩
  apply List.mem_flatMap.mpr
  exact ⟨idx K, List.mem_finRange _, by simp [PotentialMomentLayout.gramTests]⟩

theorem PotentialMomentLayout.portPass (K : Fin D.mesh.count) :
    IncludedAt w ((M₀).portCertificate K).premise ((M₀).portCertificate K).conclusion := by
  rw [portTest_eq]
  apply pass ⟨_, restrictedGramCertificate _ _ (nativeRangeOn rows tree q (idx K))
    (m.portResidual (idx K))⟩
  apply List.mem_flatMap.mpr
  exact ⟨idx K, List.mem_finRange _, by simp [PotentialMomentLayout.gramTests]⟩

theorem PotentialMomentLayout.normalPass (K : Fin D.mesh.count) (ι : D.mesh.resolved K)
    (j : Fin 12) (d : CellVars (l.withCharges w D same) (l.decodeWithPins w D same) K)
    (ab : Fin (tailDegree (R := l.decodeWithPins w D same) K ι j + 1) ×
      Fin (tailDegree (R := l.decodeWithPins w D same) K ι j + 1)) :
    let c := (V₀).normalCertificate (M₀).walls (M₀).axis K ι j d ab
    IncludedAt w c.premise c.conclusion := by
  let u := (A₀).var K d
  rcases D with ⟨cert,pieces,bounds,given,hess,labels,order,mesh,weights,model,errors,
    charges,pins,actuators,coercivity,form,pinWeight⟩
  change l.toLayout.mesh w = mesh at same
  subst mesh
  let c := m.normalTest K ι j u ab.1 ab.2
  change IncludedAt w c.premise c.conclusion
  have h := pass ⟨_,m.normalTests K⟩ (List.mem_flatMap.mpr ⟨K,List.mem_finRange _,List.mem_cons_self⟩)
  intro x hx
  refine member_of_fold (normalRegions m K) ⟨[],.ret .nil⟩ w x (h x hx) c.conclusion ?_
  unfold normalRegions
  apply List.mem_flatMap.mpr
  refine ⟨ι,Finset.mem_toList.mpr (Finset.mem_univ ι),?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨j,List.mem_finRange _,?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨u,List.mem_finRange _,?_⟩
  apply List.mem_flatMap.mpr
  exact ⟨ab.1,List.mem_finRange _,List.mem_map.mpr ⟨ab.2,List.mem_finRange _,rfl⟩⟩

/-- Replay both restricted Grams and the normal equations using the exact
physical coefficients checked by the density and port-field branches. -/
theorem PotentialMomentLayout.rangeChecks
    (actuator : Fin D.mesh.count → ℕ → ℝ → Breakdown.Space → Breakdown.Space)
    (mesh : IsCellMesh D.mesh)
    (axis : ∀ K : Fin D.mesh.count, (shift.mesh.cells (idx K)).axis = decide ((D.mesh.box K).r₁ = 0))
    (range : (S₀).Matches w)
    (density : ∀ (K : Fin D.mesh.count) (term : KeptTerm Q₀ K)
      (i j : CellVars (l.withCharges w D same) (l.decodeWithPins w D same) K), CoefficientChecks
      (keptColumns Q₀ (fun K ι => nativeLocalMatrixPoly l w D same K ι.val) K term i j)
      ((V₀).keptPolys w K term i j))
    (fields : ∀ (K : Fin D.mesh.count) (ι : D.mesh.resolved K) (j : Fin 12)
      (d : CellVars (l.withCharges w D same) (l.decodeWithPins w D same) K),
      ∀ x ∈ (D.mesh.box K).rect, WeakMargins (fun _ : Fin 1 =>
        -‖tailUnweightedForm Q₀ K ι j x
            (sourceBasis (D := l.withCharges w D same) (R := l.decodeWithPins w D same) K d) -
          atPoint x (((V₀).portPolys w).field K ι j d)‖ ^ 2)) :
    RangeMomentChecks (AssemblyCellBlocks.decodeAssembly A₀ (a.blockTables l w D same) actuator)
      W₀ (S₀).width (S₀).columns V₀ w := by
  have can : Canonical Q₀ := a.canonical l w D same
  have localValue (K : Fin D.mesh.count) (ι : D.mesh.resolved K) (x : ℝ × ℝ)
      (_ : x ∈ (D.mesh.box K).rect) :
      evaluateMatrix (nativeLocalMatrixPoly l w D same K ι.val) x =
        ((l.decodeWithPins w D same).leaves K).localMatrix ι.val x := by
    apply Matrix.ext
    intro i j
    exact nativeLocalMatrixPoly_at l w D same K ι.val x i j
  exact (M₀).sound w _ W₀ (S₀).columns can mesh
    (m.operands_match rows tree w D same keys src q actuator axis range)
    (fun K ι => nativeLocalMatrixPoly l w D same K ι.val) localValue density
    fields
    (m.normalPass rows tree w D same keys src q pass)
    (m.keptPass rows tree w D same keys src q pass)
    (m.portPass rows tree w D same keys src q pass)

end
end AlpogeBuckmaster.Translation.AssemblyPotential
