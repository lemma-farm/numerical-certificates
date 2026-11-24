import Translation.AssemblyRowFunctionalNativeRegions

namespace AlpogeBuckmaster.Translation.InstanceData.Reduction.Native

open NumericalCertificates Breakdown.CertCell CellCalculus Assembly
open AssemblyCellBlocks AssemblyCellBlocks.Packed AssemblyRows
open AssemblyGamma.NativeCertificate (tested_of_witness)
open private shapeLabel shapeSide shapeRegion from Translation.AssemblyRowFunctionalNativeRegions
noncomputable section
set_option hygiene false
set_option maxHeartbeats 2400000
set_option maxRecDepth 2400
set_option allowUnsafeReducibility true in
attribute [local reducible] InputLayout.inputs CoverViews.rawEntries
  AssemblyCellBlocks.decodeAssembly AssemblyCellBlocks.decodeBlocks

private theorem testedSideDegree {D : CellLayerData k C e m}
    {R : CellCalculusEntry D} {A : AssemblyEntry D R}
    (rows : RowConditions D R A) (cell : CellCalculusConditions D R)
    (K : Fin D.mesh.count) (i : Fin (A.blocks K).rowCount) :
    rowSideDegree A K i = (D.mesh.skeletonDeg K ((A.blocks K).rowLabel i)).toNat := by
  let label := (A.blocks K).rowLabel i
  have resolved := rows.mesh_valid.tested_sub K (rows.label_tested K i)
  have degree := (cell.layouts_valid K).layout_skeletonDeg label resolved
  exact congrArg Int.toNat degree

private theorem testShape_of_links {p q : CellPoly} {d e : ℕ} (j : Fin 3)
    (poly : p = q) (side : d = e)
    (pass : TreeGauge.EntriesVanish
      (testShapeTable p (if j = 2 then d - 1 else d) (if j = 0 then d - 1 else d))) :
    TreeGauge.EntriesVanish
      (testShapeTable q (if j = 2 then e - 1 else e) (if j = 0 then e - 1 else e)) := by
  subst q
  subst e
  exact pass

variable {n width c e m : ℕ} {P : TensorTy}
variable (s : Reduction.Layout n width c e m) (a : Sources s P)
  (v : InputLayout s a)

local notation "shift" => RowActuators.Layout.rowShift (rowLayout s)

variable (w : (v.rowShapeCertificate s a).witness)
local notation "I" => InputLayout.inputs s a v w.val
local notation "A" => CellLayerEntries.assembly (I).Y

private theorem rowShapePolynomial_at (K : Fin n) (i : Fin (v.cellPlan.rows K)) (j : Fin 3) :
    let label := shapeLabel s a v K i
    let tag := (v.assembly.codes K).rowTests i
    let test := rowTestView (shift).rows (rowFamilyInput s a) K label tag j
    cellPolyFromMatrix (rowTestViewDegree (shift).rows K label tag)
      (TreeCandidate.Program.read test w.val) = rowTestPoly (I).D K ((A).blocks K) i j := by
  intro label tag test
  let decode (x : Tensor (RowFamily.Data (shift).rows)) (ι : ℤ × ℤ) (t : ℕ) :=
    (RowFamily.decodeRows (shift).rows x).testField K ι t j
  have poly := rowTestView_at (shift).rows (rowFamilyInput s a) w.val K label tag j
  have source := congrArg (fun x => decode x label tag) (rowFamilyInput_at s a w.val)
  have codes := congrArg₂ (decode (RowShift.rowData shift (rowData s (a.data w.val))))
    (v.rowCodeLabel_eq s a w.val K i).symm (v.rowCodeTest_eq s a w.val K i).symm
  exact poly.trans (source.trans codes)

private def checkedShapeSlot
    (rows : RowConditions (I).D (I).R A)
    (cell : CellCalculusConditions (I).D (I).R)
    (K : Fin n) (i : Fin (v.cellPlan.rows K)) (j : Fin 3) :=
  let mem : shapeRegion s a v K i j ∈ v.rowShapeRegions s a := by
    refine List.mem_flatten.mpr ⟨_, List.mem_ofFn.mpr ⟨K, rfl⟩, ?_⟩
    exact List.mem_flatten.mpr ⟨_, List.mem_ofFn.mpr ⟨i, rfl⟩, List.mem_ofFn.mpr ⟨j, rfl⟩⟩
  let pass := testShapeRegion_sound _ _ _ w.val (tested_of_witness _ w mem)
  let degree := testedSideDegree (D := (I).D) (R := (I).R) («A» := A) rows cell K i
  let code := v.rowCodeLabel_eq s a w.val K i
  let tag := congrArg (fun ι => (((shift).mesh.cells K).degree ι).1.toNat) code
  let polynomial := rowShapePolynomial_at s a v w K i j
  testShape_of_links j polynomial (degree.trans tag).symm pass

theorem InputLayout.rowShapeChecks_of_native
    (rows : RowConditions (I).D (I).R A)
    (cell : CellCalculusConditions (I).D (I).R) : TestShapeChecks A := by
  intro K i j
  exact checkedShapeSlot s a v w rows cell K i j

end
end AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
