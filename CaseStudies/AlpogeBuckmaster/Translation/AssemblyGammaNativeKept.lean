import Translation.AssemblyGammaNativeKeptProgram
import Translation.AssemblyGammaNativeLowBasis
import Translation.AssemblyGammaNativeSource
import Translation.AssemblyGammaNativeModeTables
import Translation.AssemblyGammaNativeResiduals
import Translation.CellLeafBasisCandidate

namespace AlpogeBuckmaster.Translation.AssemblyGamma
open NumericalCertificates RealNode ComplexNode TreeCandidate.Program
open Breakdown.CertCell CellCalculus Assembly CellCalculusRecord
open Breakdown.CellCert.CellAnalysis Breakdown.CellCert.CellFormula
open AssemblyCellBlocks AssemblyCellBlocks.Packed AssemblyElimination Matrix
open AssemblyRows (rowRealMap rowMulMap rowComplexAt)
open CellReductionCredit (constant scalarAt)
open CellReductionPivot (binary entry)
open CellCalculusRecord.FiniteLayout (basisDegree)
open private endpoints_at from Translation.AssemblyGammaNativeProgram
open private fields from Translation.AssemblyCellBlockPack
open private start staticTable from Translation.AssemblyEliminationScalarProgram
open private gammaCharge from Translation.AssemblyGammaMatrices
open private matrixEntries keptRestriction_read from Translation.AssemblyGammaNativeResiduals
open private pair_eta from Translation.TreeCandidate
noncomputable section
set_option maxRecDepth 2600
set_option maxHeartbeats 1000000
set_option hygiene false
set_option quotPrecheck false
set_option allowUnsafeReducibility true in
attribute [local reducible] CellCalculusRecord.Layout.mesh CellCalculusLayout.mesh CellMesh.decodeMesh
  FiniteLayout.withCharges

variable {P : TensorTy} {shift : RowShift.Layout n} {k : ℕ}

theorem weightedProfiles_poly (l : FiniteLayout P shift k) (w : Tensor P)
    (D : CellLayerData k C e m) (same : l.toLayout.mesh w = D.mesh) (K : Fin D.mesh.count)
    (ι : l.pairLabels) (c : Fin 9)
    (v : CellVars (l.withCharges w D same) (l.decodeWithPins w D same) K) :
    let K' : Fin n := K.cast (congrArg CellMesh.count same).symm
    polynomialColumns (read (weightedProfiles l K' ι) w) c (l.paperRow w D same K v) =
      pullback (weightMap (D := l.withCharges w D same) (R := l.decodeWithPins w D same) K) (fun g => (l.profiles w (l.withCharges w D same) same).poly
        K ι.val g (finProdFinEquiv.symm c)) v := by
  intro K'
  let x := l.paperRow w D same K v
  have ev (i j : Fin (l.pairDegree+1)) :
      read (weightedProfiles l K' ι) w (PlaneJoins.coeffCoord c x i j) =
        match v with
        | .inl _ => 0
        | .inr g => (weightValue g : ℂ) *
          read (pairColumnMap l K' ι) w (PlaneJoins.coeffCoord c (finSumFinEquiv g) i j) := by
    unfold weightedProfiles
    rw [NativeTensor.tabulate_eval]
    change rowComplexAt (match nativeWeightSlot l K' x with
      | none => rowRealMap (constant 0)
      | some g => rowMulMap (rowRealMap (constant (weightValue g)))
          (NativeTensor.entry (pairColumnMap l K' ι) (PlaneJoins.coeffCoord c (finSumFinEquiv g) i j))) w = _
    rw [nativeWeightSlot_paper l w D same K v]
    cases v <;> simp [CellReductionCredit.constant_eval]
  erw [pullback_weight (l.withCharges w D same) (l.decodeWithPins w D same) K]
  unfold polynomialColumns
  cases v with
  | inl v => simp [physical, ev, x]
  | inr g =>
    let slice := profileSlice l K' ι.val c g
    have correspondence : tensorPolynomial (read slice w) =
        (l.profiles w (l.withCharges w D same) same).poly K ι.val g (finProdFinEquiv.symm c) :=
      profileSlice_poly l w (l.withCharges w D same) same K ι.val c g
    calc
      _ = MvPolynomial.C (weightValue g : ℂ) * tensorPolynomial (read slice w) := by
        unfold slice profileSlice
        rw [dite_eq_left ι.property]
        simp only [tensorPolynomial, physical, ev, map_mul, Finset.mul_sum, mul_assoc,
          NativeTensor.tabulate_eval, NativeTensor.entry_eval, x]
        rfl
      _ = _ := congrArg (fun f => MvPolynomial.C (weightValue g : ℂ) * f) correspondence


section
variable (l : FiniteLayout P shift k) (w : Tensor P) (D : CellLayerData k C e m)
variable (same : l.toLayout.mesh w = D.mesh) (K : Fin D.mesh.count)
local notation "J" => K.cast (congrArg CellMesh.count same).symm
local notation "Q" => l.withCharges w D same
local notation "R₀" => l.decodeWithPins w D same
local notation "F" => l.profiles w Q same

private theorem nativeKeptCross_at (ι : D.mesh.resolved K) (h : ι.val ∈ l.pairLabels)
    (valid : IsCellBox (D.mesh.box K))
    (radial height : Values P (EnergyLeaf.BasisCoefficients (basisDegree shift J)))
    (basisMatch : (⟨read radial w, read height w⟩ : EnergyLeaf.BasisTables _).Matches ((R₀).layouts K).bases)
    (x y : CellVars Q R₀ K) :
    read (nativeKeptCross l J ⟨ι.val,h⟩ radial height) w (pairCoord
      (l.paperRow w D same K x) (l.paperRow w D same K y)) =
    vectorGram (D.mesh.box K) (MvPolynomial.X 0) (lowGradPoly (D := Q) (R := R₀) K ι)
      (fun c => pullback (weightMap (D := Q) (R := R₀) K) (fun g => (F).poly K ι.val g c)) x y := by
  let a := lowBasisMap l J ι.val radial height
  let b := weightedProfiles l J ⟨ι.val,h⟩
  unfold nativeKeptCross TreeCandidate.Program.read
  rw [TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval, TensorMap.pairMaps_eval,
    readTuple a, readTuple b, endpoints_at l w same K]
  change ((crossGram 9 (l.rowCount J) _ _ true).eval
    (crossGramInputs (read a w) (read b w) (D.mesh.box K))).get .here
      (pairCoord (l.paperRow w D same K x) (l.paperRow w D same K y)) = _
  rw [crossGram_eval (read a w) (read b w) (D.mesh.box K) valid true]
  change (∑ c : Fin 9, finitePair (D.mesh.box K) (MvPolynomial.X 0)
      (polynomialColumns (read a w) c (l.paperRow w D same K y))
      (polynomialColumns (read b w) c (l.paperRow w D same K x))) = _
  unfold vectorGram
  simp only [Matrix.sum_apply, finiteGram]
  let pair (c : Grad) :=
    finitePair (D.mesh.box K) (MvPolynomial.X 0) (lowGradPoly (D := Q) (R := R₀) K ι c y)
      (pullback (weightMap (D := Q) (R := R₀) K) (fun g => (F).poly K ι.val g c) x)
  calc
    _ = ∑ c : Fin 9, pair (finProdFinEquiv.symm c) :=
      Finset.sum_congr rfl fun c _ =>
        congrArg₂ (finitePair (D.mesh.box K) (MvPolynomial.X 0))
          (lowBasisMap_poly l w D same K ι c y radial height basisMatch)
          (weightedProfiles_poly l w D same K ⟨ι.val,h⟩ c x)
    _ = ∑ c : Grad, pair c := finProdFinEquiv.symm.sum_comp pair

private theorem weightMap_column (g : Weight k) (x : CellVars Q R₀ K) :
    weightMap (D := Q) (R := R₀) K g x = if x = .inr g then (weightValue g : ℂ) else 0 := by
  cases g <;> norm_num [weightMap, weightColumn, weightValue] <;> rfl

private theorem charge_at (G : Matrix (Weight k) (Weight k) ℂ) (x y : CellVars Q R₀ K) :
    ((weightMap (D := Q) (R := R₀) K)ᴴ * G * weightMap (D := Q) (R := R₀) K) x y =
      match x,y with
      | .inr g, .inr h => (weightValue g : ℂ) * G g h * (weightValue h : ℂ)
      | _,_ => 0 := by
  classical
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, weightMap_column l w D same K]
  rcases x with x | g <;> rcases y with y | h <;>
    simp [apply_ite, ite_mul, Finset.sum_ite_eq,
      star_intCast, star_zero]

variable {p : CellPlan n} (v : p.Inputs P l.rowCount k)
local notation "gamma" => (AssemblyCouplingPacked.decode (v.couplingLayout l w D same) w).pairing K

private theorem nativeGammaCharge_at (ι : p.modes J) (x y : CellVars Q R₀ K) :
    read (nativeGammaCharge l v J ι) w (pairCoord (l.paperRow w D same K x) (l.paperRow w D same K y)) =
      gammaCharge (D := Q) (R := R₀) K gamma ι.val x y := by
  let u := l.paperRow w D same K x
  let z := l.paperRow w D same K y
  let t := binary .mul (constant 4) (nativeWeight v J ι)
  have weight : scalarAt t w = 4 * (gamma).gammaWeight ι.val := by
    rw [CellReductionPivot.binary_eval, CellReductionPivot.Arithmetic.scalar,
      CellReductionCredit.constant_eval, nativeWeight_eq l w D same v K ι]
    norm_num
  have gram (g h : Weight k) : read (nativeGram v J ι) w
      (pairCoord (finSumFinEquiv g) (finSumFinEquiv h)) = (gamma).gammaGram ι.val g h := by
    unfold TreeCandidate.Program.read
    rw [nativeGram_eval l w D same v K ι]
    change (gamma).gammaGram ι.val (finSumFinEquiv.symm (finSumFinEquiv g))
      (finSumFinEquiv.symm (finSumFinEquiv h)) = _
    simp only [Equiv.symm_apply_apply]
  unfold nativeGammaCharge
  rw [NativeTensor.tabulate_eval]
  change rowComplexAt (match nativeWeightSlot l J u, nativeWeightSlot l J z with
    | some g, some h => rowMulMap
        (rowRealMap (binary .div (constant (weightValue g * weightValue h)) t))
        (NativeTensor.entry (nativeGram v J ι) (pairCoord (finSumFinEquiv g) (finSumFinEquiv h)))
    | _,_ => rowRealMap (constant 0)) w = _
  rw [nativeWeightSlot_paper l w D same K x, nativeWeightSlot_paper l w D same K y]
  unfold gammaCharge
  rw [Matrix.smul_apply, charge_at l w D same K]
  rcases x with x | g <;> rcases y with y | h <;> simp [CellReductionCredit.constant_eval]
  simp only [CellReductionPivot.Arithmetic.scalar, Complex.ofReal_mul, Complex.ofReal_intCast,
    Complex.ofReal_inv, gram, weight, div_eq_mul_inv]
  norm_num
  ring

private theorem sum_label_transport {M : Type} [AddCommMonoid M]
    (V W : Finset Label) (same : V = W) (f : W → M) (g : V → M)
    (agree : ∀ ι : V, f ⟨ι.val, same ▸ ι.property⟩ = g ι) :
    (∑ ι : W, f ι) = ∑ ι : V, g ι := by
  subst W
  exact Finset.sum_congr rfl (fun ι _ => agree ι)

theorem nativeKeptMatrix_at (valid : IsCellBox (D.mesh.box K))
    (radial height : Values P (EnergyLeaf.BasisCoefficients (basisDegree shift J)))
    (basisMatch : (⟨read radial w,read height w⟩ : EnergyLeaf.BasisTables _).Matches ((R₀).layouts K).bases)
    (x y : CellVars Q R₀ K) :
    read (nativeKeptMatrix l v J radial height) w
      (pairCoord (l.paperRow w D same K x) (l.paperRow w D same K y)) = (F).keptMatrix K gamma x y := by
  classical
  unfold nativeKeptMatrix Profiles.keptMatrix
  rw [read_pairKernel, NativeTensor.combine_eval]
  simp only [ite_true, Matrix.sub_apply]
  congr 1
  · rw [NativeTensor.sum_eval, List.map_map]
    simp only [Function.comp_apply, Finset.sum_map_toList, Matrix.sum_apply,
      ← Finset.sum_coe_sort_eq_attach]
    apply sum_label_transport _ _ (resolved_at_native l w D same K)
    intro ι
    by_cases hi : ι.val ∈ l.pairLabels
    · have paperLabel : ι.val ∈ (F).labels := hi
      rw [dite_eq_left hi, ite_eq_left paperLabel]
      exact nativeKeptCross_at l w D same K ι hi valid radial height basisMatch x y
    · have paperLabel : ι.val ∉ (F).labels := hi
      rw [dite_eq_right hi, ite_eq_right paperLabel, NativeTensor.zero_eval, Matrix.zero_apply]
  · rw [NativeTensor.sum_eval, List.map_map]
    simp only [Function.comp_apply, Finset.sum_map_toList, Matrix.sum_apply,
      ← Finset.sum_coe_sort_eq_attach]
    conv_rhs => rw [← Finset.sum_attach]
    simp only [← Finset.sum_coe_sort_eq_attach]
    apply sum_label_transport _ _ (nativeActive_eq l w D same v K).symm
    intro ι
    have member : ι.val ∈ gammaActiveLabels v J := (nativeActive_eq l w D same v K).symm ▸ ι.property
    exact nativeGammaCharge_at l w D same K v ⟨ι.val,(Finset.mem_filter.mp member).1⟩ x y

theorem nativeKeptRemainder_at (valid : IsCellBox (D.mesh.box K))
    (radial height : Values P (EnergyLeaf.BasisCoefficients (basisDegree shift J)))
    (basisMatch : (⟨read radial w,read height w⟩ : EnergyLeaf.BasisTables _).Matches ((R₀).layouts K).bases)
    (x y : CellVars Q R₀ K) :
    read (nativeKeptRemainder l v J radial height) w
      (pairCoord (l.paperRow w D same K x) (l.paperRow w D same K y)) =
        ((F).keptMatrix (R := R₀) K gamma -
          ((decodeAssembly (p.axes l w D same) (v.blockTables l w D same)
            (AssemblyRows.cellActuatorModel Q)).blocks K).pairingKept) x y := by
  unfold nativeKeptRemainder
  rw [read_pairKernel, NativeTensor.combine_eval, ite_eq_left rfl,
    nativeKeptMatrix_at l w D same K v valid radial height basisMatch]
  change _ - _ = _ - (v.blockTables l w D same K).pairingKept
    (pairCoord (l.paperRow w D same K x) (l.paperRow w D same K y))
  rw [v.blockTables_static l w D same K, read_pipeMaps]
  rfl


private theorem nativeKeptRemainder_read (valid : IsCellBox (D.mesh.box K))
    (radial height : Values P (EnergyLeaf.BasisCoefficients (basisDegree shift J)))
    (basisMatch : (⟨read radial w,read height w⟩ : EnergyLeaf.BasisTables _).Matches ((R₀).layouts K).bases) :
    let a := (F).keptMatrix (R := R₀) K gamma -
      ((decodeAssembly (p.axes l w D same) (v.blockTables l w D same)
        (AssemblyRows.cellActuatorModel Q)).blocks K).pairingKept
    let row := l.paperRow w D same K
    read (nativeKeptRemainder l v J radial height) w =
      matrixEntries (a.submatrix row.symm row.symm) := by
  intro a row
  funext o
  let i : Fin (l.rowCount J) := o 0
  let j : Fin (l.rowCount J) := o 1
  have index : pairCoord (row (row.symm i)) (row (row.symm j)) = o :=
    (congrArg₂ pairCoord (row.apply_symm_apply i) (row.apply_symm_apply j)).trans (pair_eta o)
  exact (congrArg (read (nativeKeptRemainder l v J radial height) w) index.symm).trans
    (nativeKeptRemainder_at l w D same K v valid radial height basisMatch (row.symm i) (row.symm j))


/-- The kept restriction uses the native remainder and the common signed range. -/
theorem nativeKeptRestriction_read (valid : IsCellBox (D.mesh.box K))
    (radial height : Values P (EnergyLeaf.BasisCoefficients (basisDegree shift J)))
    (basisMatch : (⟨read radial w,read height w⟩ : EnergyLeaf.BasisTables _).Matches ((R₀).layouts K).bases)
    (range : Values P (CMat (l.rowCount J) r)) (columns : Matrix (CellVars Q R₀ K) (Fin r) ℂ)
    (matched : read range w = matrixEntries (columns.submatrix (l.paperRow w D same K).symm id)) :
    read ((range.pairMaps (nativeKeptRemainder l v J radial height)).pipeMaps
      (keptRestriction (l.rowCount J) r)) w =
      keptTable (D := Q) (R := R₀) F K
        (decodeAssembly (p.axes l w D same) (v.blockTables l w D same)
          (AssemblyRows.cellActuatorModel Q)) gamma columns := by
  have form := nativeKeptRemainder_read l w D same K v valid radial height basisMatch
  exact keptRestriction_read (l.paperRow w D same K) columns _ range
    (nativeKeptRemainder l v J radial height) w matched form

end

end
end AlpogeBuckmaster.Translation.AssemblyGamma
