import Translation.TreeCandidateKeyDictionaryProgram
import Translation.TreeCandidateKeyColumns
import Translation.TreeCandidateDatumKeyCode
import Translation.TreeGaugeStack
import Translation.TreeRowNative

namespace AlpogeBuckmaster.Translation.TreeCandidate.Static
open NumericalCertificates RealNode Breakdown.CertCell
open CellCalculusRecord (FiniteLayout NativeVar)
open CellReductionCredit (ScalarMap scalarAt scalarAt_eval scalarCoord)
open Program
open ComplexNode.CoordinateEvaluation
open TreeGaugePhysical (stackScalars stackScalars_read)
open private columnAt squaredDistanceKernel squaredDistance separation equalityKernel agreement
  nativeVariables nativeColumnMap from Translation.TreeCandidateKeyDictionaryProgram
noncomputable section

private def columnIndex : KeyColumn → Fin 8
  | .kind => 0
  | .mode => 1
  | .radial => 2
  | .level => 3
  | .lower => 4
  | .upper => 5
  | .component => 6
  | .degree => 7

private theorem columnAt_index (c : KeyColumn) : columnAt (columnIndex c) = c := by
  cases c <;> rfl

private theorem squaredDistanceKernel_at (a b : Tensor (Vec 8)) (o : Coord []) :
    (squaredDistanceKernel.eval (.cons a (.cons b .nil))).get .here o =
      ∑ i : Fin 8, (a (vecCoord i) - b (vecCoord i))^2 := by
  change (∑ u : Coord [8], ∑ v : Coord [8],
    (ComplexNode.CoordinateEvaluation.gate (u 0) (v 0) : ℝ) * (a u - b v)^2) = _
  simp_rw [sumVector]
  change (∑ i : Fin 8, ∑ j : Fin 8,
    (ComplexNode.CoordinateEvaluation.gate i j : ℝ) * (a (vecCoord i) - b (vecCoord j))^2) = _
  simp [gate_cast, ite_mul]

private theorem squaredDistance_at (a b : KeyColumn → ScalarMap P) (w : Tensor P) :
    scalarAt (squaredDistance a b) w =
      ∑ i : Fin 8, (scalarAt (a (columnAt i)) w - scalarAt (b (columnAt i)) w)^2 := by
  change Program.read (squaredDistance a b) w scalarCoord = _
  rw [squaredDistance, read_pairKernel, squaredDistanceKernel_at]
  simp only [stackScalars_read, Function.comp_apply]
  rfl

private theorem equalityKernel_at (d ε : ℝ) (o : Coord []) :
    (equalityKernel.eval (.cons (fun _ => d) (.cons (fun _ => ε) .nil))).get .here o = ε - d := by
  change ε - d + 0 + 0 = ε - d
  rw [add_zero, add_zero]

private theorem separation_of_witness (rs : List (Region P (Tests width)))
    (w : (Program.certificate rs).witness) (m : ScalarMap P) (hm : separation m ∈ rs) :
    0 < scalarAt m w.val := by
  have h := witness_mem rs w _ hm (fun _ => 0) 1 zero_lt_one
  change allPositive [[]] ((static m).eval (.cons w.val (tests (fun _ => 0) 1))) at h
  rw [static_eval, scalarAt_eval] at h
  exact h.1 scalarCoord

private theorem agreement_of_witness (rs : List (Region P (Tests width)))
    (w : (Program.certificate rs).witness) (m : ScalarMap P) (hm : agreement m ∈ rs) :
    scalarAt m w.val ≤ 0 := by
  by_contra! h
  have check := witness_mem rs w _ hm (fun _ => 0) _ h
  rw [agreement, kernel_mem, TensorMap.pairMaps_eval, static_eval, scalarAt_eval, slack_eval] at check
  have gap := check.1 scalarCoord
  change 0 < (equalityKernel.eval (.cons (fun _ => scalarAt m w.val)
    (.cons (fun _ => scalarAt m w.val) .nil))).get .here scalarCoord at gap
  rw [equalityKernel_at, sub_self] at gap
  exact lt_irrefl 0 gap

private theorem columns_at_of_agreement (a b : KeyColumn → ScalarMap P) (w : Tensor P)
    (h : scalarAt (squaredDistance a b) w ≤ 0) :
    ∀ c, scalarAt (a c) w = scalarAt (b c) w := by
  rw [squaredDistance_at] at h
  intro c
  have le := Finset.single_le_sum (f := fun i : Fin 8 =>
      (scalarAt (a (columnAt i)) w - scalarAt (b (columnAt i)) w)^2)
    (fun i _ => sq_nonneg _) (Finset.mem_univ (columnIndex c))
  have zero := le.trans h
  simp only [columnAt_index] at zero
  exact sub_eq_zero.mp (by nlinarith)

variable {s : RowShift.Layout n} {l : FiniteLayout Q s k}

private theorem mem_nativeVariables (l : FiniteLayout Q s k) (K : Fin n) (a : NativeVar s K) :
    a ∈ nativeVariables l K := by
  apply List.mem_filterMap.mpr
  refine ⟨l.cellRow K (.inl (.inl a)), List.mem_finRange _, ?_⟩
  rw [Equiv.symm_apply_apply]

variable (l) (q : KeyTable Q s keys) (cellView : Values P Q)

theorem KeyTable.columnMap_at (w : Tensor P) (D : CellLayerData k C e m)
    (same : l.toLayout.mesh (read cellView w) = D.mesh) (i : Fin keys) (c : KeyColumn) :
    scalarAt (q.columnMap l cellView i c) w = c.read ((q.dictionary i).read l (read cellView w) D same) := by
  change read (q.columnMap l cellView i c) w scalarCoord = _
  rw [KeyTable.columnMap, read_pipeMaps]
  exact KeySource.columnMap_eval l (read cellView w) D same (datumKeyColumn l)
    (fun K a c => datumKeyColumn_at l (read cellView w) D same K a c scalarCoord) (q.dictionary i) c

variable {address : KeyAddress s keys} {width : ℕ}
    (w : (q.dictionaryCertificate l cellView address width).witness)
    (D : CellLayerData k C e m) (same : l.toLayout.mesh (read cellView w.val) = D.mesh)

private theorem ordered_key_ne {i j : Fin keys} (ij : i < j) :
    (q.dictionary i).read l (read cellView w.val) D same ≠
      (q.dictionary j).read l (read cellView w.val) D same := by
  intro sameKey
  have member : separation (squaredDistance (q.columnMap l cellView i) (q.columnMap l cellView j)) ∈
      q.dictionaryRegions l cellView address width := by
    apply List.mem_append_left
    apply List.mem_flatMap.mpr
    refine ⟨i, List.mem_finRange _, List.mem_map.mpr ⟨j, ?_, rfl⟩⟩
    exact List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true ij⟩
  have separated := separation_of_witness _ w _ member
  rw [squaredDistance_at] at separated
  simp only [q.columnMap_at l cellView w.val D same, sameKey, sub_self, zero_pow (by decide : 2 ≠ 0),
    Finset.sum_const_zero, lt_self_iff_false] at separated

/-- The physical dictionary has no repeated keys on a passing tensor. -/
theorem KeyTable.dictionary_injective :
    Function.Injective (fun i => (q.dictionary i).read l (read cellView w.val) D same) := by
  intro i j h
  rcases lt_trichotomy i j with lt | eq | gt
  · exact False.elim (ordered_key_ne l q cellView w D same lt h)
  · exact eq
  · exact False.elim (ordered_key_ne l q cellView w D same gt h.symm)

/-- An addressed entry equals the actual key of the datum in the decoded cell. -/
theorem KeyTable.native_key_eq (K : Fin n) (a : NativeVar s K) :
    (q.dictionary (address K a)).read l (read cellView w.val) D same =
      TreeGauge.rowKey (l.decodeWithPins (read cellView w.val) D same)
        (paperDatum l (read cellView w.val) D same K a) := by
  have member : agreement (squaredDistance (q.columnMap l cellView (address K a))
      (nativeColumnMap l cellView K a)) ∈ q.dictionaryRegions l cellView address width := by
    apply List.mem_append_right
    exact List.mem_flatMap.mpr ⟨K, List.mem_finRange _,
      List.mem_map.mpr ⟨a, mem_nativeVariables l K a, rfl⟩⟩
  have gap := agreement_of_witness _ w _ member
  have canon := datumKey_canonical l (read cellView w.val) D same
  apply canonicalKey_ext (KeySource.canonical l (read cellView w.val) D same canon _) (canon K a)
  intro c
  have col := columns_at_of_agreement _ _ w.val gap c
  rw [q.columnMap_at l cellView w.val D same] at col
  change _ = read (nativeColumnMap l cellView K a c) w.val scalarCoord at col
  rw [nativeColumnMap, read_pipeMaps] at col
  exact col.trans (datumKeyColumn_at l (read cellView w.val) D same K a c scalarCoord)

end
end AlpogeBuckmaster.Translation.TreeCandidate.Static
