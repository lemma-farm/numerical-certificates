import Auxiliary.PotentialSeries
import Translation.JetIndices
import Translation.JetCoefficients

namespace AlpogeBuckmaster.Translation.PotentialSeries
open NumericalCertificates JetSpline Breakdown.PotentialShape
open Breakdown.CertCell.GivenShape (JetDof IsJetAxis IsJetClass)
open Breakdown.CellCert.GivenFields (cellCount)
open private index_lt from Translation.JetCoefficients
noncomputable section

def ScalarLayout.decode (s : ScalarLayout P) (w : Tensor P) : PotScalar :=
  ⟨JetSpline.decode s.t s.x (s.values w), s.lowOrder, s.highOrder, s.axisPower⟩

private theorem t_cells (s : ScalarLayout P) (w : Tensor P) :
    cellCount (s.decode w).amp.tAxis.breaks = s.t.cells := by
  simp [ScalarLayout.decode, JetSpline.decode, Axis.decode, cellCount]

private theorem x_cells (s : ScalarLayout P) (w : Tensor P) :
    cellCount (s.decode w).amp.xAxis.breaks = s.x.cells := by
  simp [ScalarLayout.decode, JetSpline.decode, Axis.decode, cellCount]

variable {s : ScalarLayout P} {w : Tensor P} {k : Kind} {b : Bool}

theorem axes_of_pass (h : ScalarPass s w k b) :
    IsJetAxis (s.decode w).amp.tAxis 0 1 ∧ IsJetAxis (s.decode w).amp.xAxis (-1) 1 :=
  decoded_axes _ _ (meshWitness h)

theorem class_of_pass (h : ScalarPass s w k b) :
    IsJetClass k.smoothOrder k.smoothOrder (s.decode w).amp := by
  have orders := orders_of_pass h
  exact decoded_class _ _ (meshWitness h) _ _ orders.1 orders.2.1

private theorem start_zero (h : ScalarPass s w k b) :
    StartVanishOrder (s.decode w).amp (s.startOrder k b) := by
  intro p hp q
  have bound := lt_of_lt_of_le hp (orders_of_pass h).2.2.1
  have row : s.t.index (.node 0 p) = some p := by simp [Axis.index, bound]
  cases col : s.x.index q with
  | none => exact decode_unsupported _ _ _ (Or.inr col)
  | some j =>
    rw [ScalarLayout.decode, decoded_coef _ _ _ _ _ row col]
    apply zero_of_check
    intro ε hε
    apply h _ _ ε hε
    have mem : zeroCheck s.t s.x p j ∈ startChecks s k b :=
      List.mem_flatMap.mpr ⟨p, List.mem_range.mpr hp,
        List.mem_map.mpr ⟨j, List.mem_range.mpr (index_lt _ _ col), rfl⟩⟩
    simp [scalarChecks, mem]

private theorem end_zero (h : ScalarPass s w k b) :
    EndVanishOrder (s.decode w).amp (s.endOrder k) := by
  intro p hp q
  rw [t_cells]
  have bound := lt_of_lt_of_le hp (orders_of_pass h).2.2.2.1
  have row : s.t.index (.node s.t.cells p) = some (s.t.cells*s.t.depth+p) := by
    simp [Axis.index, bound]
  cases col : s.x.index q with
  | none => exact decode_unsupported _ _ _ (Or.inr col)
  | some j =>
    rw [ScalarLayout.decode, decoded_coef _ _ _ _ _ row col]
    apply zero_of_check
    intro ε hε
    apply h _ _ ε hε
    have mem : zeroCheck s.t s.x (s.t.cells*s.t.depth+p) j ∈ endChecks s k :=
      List.mem_flatMap.mpr ⟨p, List.mem_range.mpr hp,
        List.mem_map.mpr ⟨j, List.mem_range.mpr (index_lt _ _ col), rfl⟩⟩
    simp [scalarChecks, mem]

theorem start_of_pass (h : ScalarPass s w k b) :
    ∃ z ≤ (s.decode w).amp.tAxis.depth, k.startBound b ≤ (s.decode w).lowOrder + z ∧
      StartVanishOrder (s.decode w).amp z := by
  refine ⟨s.startOrder k b, (orders_of_pass h).2.2.1, ?_, start_zero h⟩
  change k.startBound b ≤ s.lowOrder + (k.startBound b - s.lowOrder)
  omega

theorem end_of_pass (h : ScalarPass s w k b) :
    ∃ z ≤ (s.decode w).amp.tAxis.depth, k.endBound ≤ (s.decode w).highOrder + z ∧
      EndVanishOrder (s.decode w).amp z := by
  refine ⟨s.endOrder k, (orders_of_pass h).2.2.2.1, ?_, end_zero h⟩
  change k.endBound ≤ s.highOrder + (k.endBound - s.highOrder)
  omega

private theorem endColumns_mem (a : Axis) (d : a.Dof)
    (h : dofMeetsEndCells a.cells (a.paperDof d)) : (a.address d).val ∈ endColumns a := by
  rcases d with ⟨i,p⟩ | ⟨i,p⟩
  · rw [address_node]
    apply List.mem_append_left
    exact List.mem_flatMap.mpr ⟨i.val, List.mem_filter.mpr ⟨List.mem_range.mpr i.isLt,
      decide_eq_true h⟩, List.mem_map.mpr ⟨p.val, List.mem_range.mpr p.isLt, rfl⟩⟩
  · rw [address_bubble]
    apply List.mem_append_right
    exact List.mem_flatMap.mpr ⟨i.val, List.mem_filter.mpr ⟨List.mem_range.mpr i.isLt,
      decide_eq_true h⟩, List.mem_map.mpr ⟨p.val, List.mem_range.mpr p.isLt, rfl⟩⟩

theorem axis_of_pass (h : ScalarPass s w k true) (hk : k = .theta ∨ k = .phi) :
    1 ≤ (s.decode w).axisPower ∨ AxisCellsVanish (s.decode w).amp := by
  by_cases power : 1 ≤ s.axisPower
  · exact Or.inl power
  right
  have zero : s.axisPower = 0 := by omega
  intro d e he hEnd
  rw [x_cells] at hEnd
  have valid := (index_isSome_iff s.x (s.values w) (s.t.cells+1) e).mpr he
  obtain ⟨q, rfl⟩ := exists_paperDof _ _ valid
  cases row : s.t.index d with
  | none => exact decode_unsupported _ _ _ (Or.inl row)
  | some i =>
    rw [ScalarLayout.decode, decoded_coef _ _ _ _ _ row (index_paperDof _ _)]
    apply zero_of_check
    intro ε hε
    apply h _ _ ε hε
    have mem : zeroCheck s.t s.x i (s.x.address q).val ∈ axisChecks s k true := by
      rw [axisChecks, ite_eq_left ⟨hk,rfl,zero⟩]
      exact List.mem_flatMap.mpr ⟨i, List.mem_range.mpr (index_lt _ _ row),
        List.mem_map.mpr ⟨_, endColumns_mem _ _ hEnd, rfl⟩⟩
    simp [scalarChecks, mem]

theorem pressure_axis_of_pass (h : ScalarPass s w .pressure true) :
    1 ≤ (s.decode w).axisPower ∧
      (1 ≤ (s.decode w).lowOrder ∨ StartVanishOrder (s.decode w).amp 1) := by
  refine ⟨(orders_of_pass h).2.2.2.2 rfl rfl, ?_⟩
  by_cases low : 1 ≤ s.lowOrder
  · exact Or.inl low
  have lowZero : s.lowOrder = 0 := by omega
  exact Or.inr (by simpa [ScalarLayout.startOrder, Kind.startBound, lowZero] using start_zero h)

theorem pressure_start_of_pass (h : ScalarPass s w .pressure false) :
    1 ≤ (s.decode w).lowOrder ∨ StartRowConstant (s.decode w).amp := by
  by_cases low : 1 ≤ s.lowOrder
  · exact Or.inl low
  have lowZero : s.lowOrder = 0 := by omega
  have row : s.t.index (.node 0 0) = some 0 := by simp [Axis.index, Axis.depth]
  right
  constructor
  · intro e he notValue
    have valid := (index_isSome_iff s.x (s.values w) (s.t.cells+1) e).mpr he
    obtain ⟨q, rfl⟩ := exists_paperDof _ _ valid
    rw [ScalarLayout.decode, decoded_coef _ _ _ _ _ row (index_paperDof _ _)]
    apply zero_of_check
    intro ε hε
    apply h _ _ ε hε
    have mem : zeroCheck s.t s.x 0 (s.x.address q).val ∈ startRowChecks s .pressure false := by
      rw [startRowChecks, ite_eq_left ⟨rfl,rfl,lowZero⟩]
      rcases q with ⟨i,p⟩ | ⟨i,p⟩
      · have hp : p.val ≠ 0 := fun eq => notValue i.val (by simp [Axis.paperDof, eq])
        rw [address_node]
        apply List.mem_append_left
        exact List.mem_flatMap.mpr ⟨i.val, List.mem_range.mpr i.isLt,
          List.mem_map.mpr ⟨p.val, List.mem_range.mpr p.isLt, ite_eq_right hp⟩⟩
      · rw [address_bubble]
        apply List.mem_append_right
        have addr : i.val*s.x.bubbles+p.val < s.x.cells*s.x.bubbles := by
          calc
            _ < i.val*s.x.bubbles+s.x.bubbles := Nat.add_lt_add_left p.isLt _
            _ = (i.val+1)*s.x.bubbles := by rw [Nat.add_mul, Nat.one_mul]
            _ ≤ _ := Nat.mul_le_mul_right _ i.isLt
        exact List.mem_map.mpr ⟨i.val*s.x.bubbles+p.val, List.mem_range.mpr addr, by congr 1; omega⟩
    simp [scalarChecks, mem]
  · intro i j hi hj
    rw [x_cells] at hi hj
    have same (i : ℕ) (hi : i ≤ s.x.cells) :
        packedCoef s.t s.x (s.values w) 0 0 = packedCoef s.t s.x (s.values w) 0 (i*s.x.depth) := by
      apply constant_of_check
      intro ε hε
      apply h _ _ ε hε
      have mem : constantCheck s.t s.x (i*s.x.depth) ∈ startRowChecks s .pressure false := by
        rw [startRowChecks, ite_eq_left ⟨rfl,rfl,lowZero⟩]
        apply List.mem_append_left
        exact List.mem_flatMap.mpr ⟨i, List.mem_range.mpr (Nat.lt_succ_of_le hi),
          List.mem_map.mpr ⟨0, List.mem_range.mpr (Nat.zero_lt_succ _), ite_eq_left rfl⟩⟩
      simp [scalarChecks, mem]
    have index_node (i : ℕ) (hi : i ≤ s.x.cells) : s.x.index (.node i 0) = some (i*s.x.depth) := by
      simp [Axis.index, Axis.depth, hi]
    rw [ScalarLayout.decode, decoded_coef _ _ _ _ _ row (index_node i hi),
      decoded_coef _ _ _ _ _ row (index_node j hj)]
    exact (same i hi).symm.trans (same j hj)

end
end AlpogeBuckmaster.Translation.PotentialSeries
