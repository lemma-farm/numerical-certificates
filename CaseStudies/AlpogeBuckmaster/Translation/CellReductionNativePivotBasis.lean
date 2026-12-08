import Translation.CellReductionNativePivotData
import Translation.CellBasisCandidate
import Translation.CellBoxReplay
import Translation.CellReductionJoin

namespace AlpogeBuckmaster.Translation.CellCalculusRecord
open NumericalCertificates RealNode ComplexNode EnergyLeaf
open Breakdown.CellCert.CellAnalysis Breakdown.CellCert.CellFormula
open CellReductionCredit (ScalarMap scalarAt scalarAt_eval)
open CellReductionPivot
open private member_of_fold from Auxiliary.CellMesh
noncomputable section

private structure BasisSpec (P : TensorTy) where
  degree : ℕ
  coef : TensorMap [P] [BasisCoefficients degree]
  lo : ScalarMap P
  hi : ScalarMap P
  shift : ℕ

private def BasisSpec.region (a : BasisSpec P) (r : Region (BasisCoefficients a.degree) [R0,R0,R0]) :
    Region P [R0] :=
  let data : TensorMap [P,R0] [P] := .ret (.cons .here .nil)
  let slack : TensorMap [P,R0] [R0] := .ret (.cons (.next .here) .nil)
  let f := a.coef.pairMaps (a.lo.pairMaps a.hi)
  ⟨r.shapes, ((data.pipeMaps f).pairMaps slack).pipeMaps r.residuals⟩

private def BasisSpec.regions (a : BasisSpec P) : List (Region P [R0]) :=
  (CellBasis.checks a.degree a.shift).map a.region

private def positiveSlack (ε : ℝ) : Tuple Tensor [R0] := .cons (fun _ => ε) .nil

private theorem BasisSpec.region_mem (a : BasisSpec P) (r : Region (BasisCoefficients a.degree) [R0,R0,R0])
    (w : Tensor P) (ε : ℝ) :
    (a.region r).Mem w (positiveSlack ε) ↔
      r.Mem (project a.coef w) (CellBasis.samples (scalarAt a.lo w) (scalarAt a.hi w) ε) := by
  unfold BasisSpec.region Region.Mem
  simp only [TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval]
  change allPositive r.shapes (r.residuals.eval
    (((a.coef.eval (.cons w .nil)).append
      ((a.lo.eval (.cons w .nil)).append (a.hi.eval (.cons w .nil)))).append (positiveSlack ε))) ↔ _
  rw [projection_tuple a.coef, scalarAt_eval a.lo, scalarAt_eval a.hi]
  rfl

private theorem BasisSpec.checked (a : BasisSpec P) (w : Tensor P)
    (h : ∀ ε : ℝ, 0 < ε → ∀ r ∈ a.regions, r.Mem w (positiveSlack ε)) :
    CellBasis.Checked (project a.coef w) a.shift (scalarAt a.lo w) (scalarAt a.hi w) := by
  constructor
  intro r hr ε he
  exact (a.region_mem r w ε).mp (h ε he _ (List.mem_map_of_mem hr))

variable {P : TensorTy} {s : RowShift.Layout n} {k : ℕ}

private def radialSpec {L : CellLayout} (a : PolynomialMaps P L) : BasisSpec P :=
  ⟨L.degCoef,a.radial,a.r₁,a.r₂,if a.axis then 1 else 0⟩

private def heightSpec {L : CellLayout} (a : PolynomialMaps P L) : BasisSpec P :=
  ⟨L.degCoef,a.height,a.z₁,a.z₂,0⟩

private def faceSpec {L : CellLayout} (a : PolynomialMaps P L) (f : Fin L.segCount) : BasisSpec P :=
  ⟨L.degSide+1,a.face f,if a.radialFace f then a.z₁ else a.r₁,if a.radialFace f then a.z₂ else a.r₂,0⟩

private def cellSpecs {L : CellLayout} (a : PolynomialMaps P L) : List (BasisSpec P) :=
  radialSpec a :: heightSpec a :: (List.finRange L.segCount).map (faceSpec a)

private def allSpecs (l : Layout P s k) (b : NativePivotBases P s) : List (BasisSpec P) :=
  (List.finRange n).flatMap fun K => (CellBoxReplay.labelList (s.mesh.cells K).resolved).flatMap fun ι =>
    cellSpecs (l.pivotPolynomials b (fun _ => 0) K ι)

private def allRegions (l : Layout P s k) (b : NativePivotBases P s) : List (Region P [R0]) :=
  (allSpecs l b).flatMap BasisSpec.regions

/-- Certify the basis coefficients used by the actual relation-block program. -/
def Layout.pivotBasisCertificate (l : Layout P s k) (b : NativePivotBases P s) : Certificate P [R0] where
  premise := ⟨[[]], .ret (.cons (.next .here) .nil)⟩
  conclusion := (allRegions l b).foldr Region.inter ⟨[],.ret .nil⟩

private theorem spec_pass (l : Layout P s k) (b : NativePivotBases P s) (w : Tensor P)
    (pass : IncludedAt w (l.pivotBasisCertificate b).premise (l.pivotBasisCertificate b).conclusion)
    (K : Fin n) (ι : (s.mesh.cells K).resolved) (a : BasisSpec P)
    (listed : a ∈ cellSpecs (l.pivotPolynomials b (fun _ => 0) K ι)) :
    CellBasis.Checked (project a.coef w) a.shift (scalarAt a.lo w) (scalarAt a.hi w) := by
  apply a.checked w
  intro ε he r hr
  have premise : (l.pivotBasisCertificate b).premise.Mem w (positiveSlack ε) := ⟨fun _ => he,trivial⟩
  have aa : a ∈ allSpecs l b := by
    unfold allSpecs
    exact List.mem_flatMap.mpr ⟨K,List.mem_finRange K,List.mem_flatMap.mpr
      ⟨ι,CellBoxReplay.mem_labelList _ _,listed⟩⟩
  have m : r ∈ allRegions l b := List.mem_flatMap.mpr ⟨a,aa,hr⟩
  exact member_of_fold _ _ _ _ (pass _ premise) r m

private theorem radialSpec_same (l : Layout P s k) (b : NativePivotBases P s)
    (u v : Tensor (RowShift.Data s)) (K : Fin n) (ι : (s.mesh.cells K).resolved) :
    radialSpec (l.pivotPolynomials b u K ι) = radialSpec (l.pivotPolynomials b v K ι) := by
  simp only [radialSpec, Layout.pivotPolynomials, CellCalculusLayout.layout,
    CellCalculusLayout.modeLayout, CellCalculusLayout.mesh, CellMesh.decodeMesh]
  rfl

private theorem heightSpec_same (l : Layout P s k) (b : NativePivotBases P s)
    (u v : Tensor (RowShift.Data s)) (K : Fin n) (ι : (s.mesh.cells K).resolved) :
    heightSpec (l.pivotPolynomials b u K ι) = heightSpec (l.pivotPolynomials b v K ι) := by
  simp only [heightSpec, Layout.pivotPolynomials, CellCalculusLayout.layout,
    CellCalculusLayout.modeLayout, CellCalculusLayout.mesh, CellMesh.decodeMesh]

private theorem faceSpec_same (l : Layout P s k) (b : NativePivotBases P s)
    (u v : Tensor (RowShift.Data s)) (K : Fin n) (ι : (s.mesh.cells K).resolved)
    (f : Fin (CellCalculusLayout.sideCount (s.mesh.cells K).axis)) :
    faceSpec (l.pivotPolynomials b u K ι) f = faceSpec (l.pivotPolynomials b v K ι) f := by
  simp only [faceSpec, Layout.pivotPolynomials, CellCalculusLayout.layout,
    CellCalculusLayout.modeLayout, CellCalculusLayout.mesh, CellMesh.decodeMesh]
  rfl

set_option maxHeartbeats 700000 in
/-- The selected degree and face orientation identify the basis checks on
the physical cell and its actual faces. -/
theorem Layout.nativeBasis_checked_of_pass (l : Layout P s k) (b : NativePivotBases P s)
    (w : Tensor P) (pass : IncludedAt w (l.pivotBasisCertificate b).premise (l.pivotBasisCertificate b).conclusion)
    (K : Fin n) (ι : (s.mesh.cells K).resolved)
    (axis : ((l.mesh w).box K).r₁ = 0 ↔ (s.mesh.cells K).axis = true) :
    let L := CellCalculusLayout.layout s (l.rowData w) K ι
    let p := (l.pivotPolynomials b (l.rowData w) K ι).input w
    CellBasis.Checked p.volume.radial (if L.box.r₁ = 0 then 1 else 0) L.box.r₁ L.box.r₂ ∧
    CellBasis.Checked p.volume.height 0 L.box.z₁ L.box.z₂ ∧
    ∀ f, CellBasis.Checked (p.face f) 0 (L.segment f).lo (L.segment f).hi := by
  let L := CellCalculusLayout.layout s (l.rowData w) K ι
  let a := l.pivotPolynomials b (l.rowData w) K ι
  have g : a.Geometry w := l.pivotGeometry b w K ι axis
  have rad := spec_pass l b w pass K ι (radialSpec a) (by
    change radialSpec (l.pivotPolynomials b (l.rowData w) K ι) ∈ _
    rw [radialSpec_same l b (l.rowData w) (fun _ => 0) K ι]
    exact List.mem_cons_self ..)
  have height := spec_pass l b w pass K ι (heightSpec a) (by
    change heightSpec (l.pivotPolynomials b (l.rowData w) K ι) ∈ _
    rw [heightSpec_same l b (l.rowData w) (fun _ => 0) K ι]
    exact List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have face (f : Fin L.segCount) := spec_pass l b w pass K ι (faceSpec a f) (by
    let j : Fin (CellCalculusLayout.sideCount (s.mesh.cells K).axis) := f
    change faceSpec (l.pivotPolynomials b (l.rowData w) K ι) j ∈ _
    rw [faceSpec_same l b (l.rowData w) (fun _ => 0) K ι j]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_map.mpr ⟨j,List.mem_finRange j,rfl⟩)))
  refine ⟨?_,?_,?_⟩
  · change CellBasis.Checked (project a.radial w) (if a.axis then 1 else 0)
      (scalarAt a.r₁ w) (scalarAt a.r₂ w) at rad
    rw [g.r₁, g.r₂] at rad
    simp only [g.axis] at rad
    change CellBasis.Checked (project a.radial w) (if L.box.r₁ = 0 then 1 else 0) L.box.r₁ L.box.r₂
    exact rad
  · change CellBasis.Checked (project a.height w) 0 (scalarAt a.z₁ w) (scalarAt a.z₂ w) at height
    rw [g.z₁, g.z₂] at height
    exact height
  · intro f
    have hlo : scalarAt (faceSpec a f).lo w = (L.segment f).lo := by
      cases h : a.radialFace f <;> simpa [faceSpec,h,g.z₁,g.r₁] using g.lo f
    have hhi : scalarAt (faceSpec a f).hi w = (L.segment f).hi := by
      cases h : a.radialFace f <;> simpa [faceSpec,h,g.z₂,g.r₂] using g.hi f
    have checked := face f
    rw [hlo,hhi] at checked
    exact checked

end
end AlpogeBuckmaster.Translation.CellCalculusRecord
