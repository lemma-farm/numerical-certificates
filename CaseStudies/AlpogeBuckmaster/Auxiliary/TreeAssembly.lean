import Auxiliary.TreePivot

namespace AlpogeBuckmaster.Translation.SignedTree
open NumericalCertificates RealNode
noncomputable section

structure AssemblyTables (nodes leaves cols width : Nat) where
  leafOwner : Tensor (Flags leaves)
  leaf : Tensor (Forms leaves width)
  parent : Tensor (Flags nodes)
  front : Tensor (Forms nodes width)
  columnOwner : Tensor (Flags cols)
  column : Tensor (Mat width cols)

def AssemblyTables.topologyArgs (d : AssemblyTables nodes leaves cols width) :
    Tuple Tensor [Flags nodes, Flags leaves, Flags cols] :=
  .cons d.parent (.cons d.leafOwner (.cons d.columnOwner .nil))

def AssemblyTables.assembleArgs (d : AssemblyTables nodes leaves cols width) :
    Tuple Tensor [Flags leaves, Forms leaves width, Flags nodes, Forms nodes width, Flags cols, Mat width cols] :=
  .cons d.leafOwner (.cons d.leaf (.cons d.parent (.cons d.front (.cons d.columnOwner (.cons d.column .nil)))))

def decodeNode (nodes : Nat) (id : ℤ) : Option (Fin nodes) :=
  if h : 0 ≤ id ∧ id.toNat < nodes then some ⟨id.toNat,h.2⟩ else none

theorem decodeNode_eq_some (id : ℤ) (ν : Fin nodes) : decodeNode nodes id = some ν ↔ id = ν.val := by
  constructor
  · unfold decodeNode
    split_ifs with h
    · intro eq
      have value : id.toNat = ν.val := congrArg Fin.val (Option.some.inj eq)
      exact (Int.toNat_of_nonneg h.1).symm.trans (congrArg Int.ofNat value)
    · simp
  · intro h
    subst id
    simp [decodeNode,ν.isLt]

private def gate (a b : ℤ) : ℝ := ((if a - b = 0 then 1 else 0 : ℤ) : ℝ)

private theorem gate_eq (a b : ℤ) : gate a b = if a = b then 1 else 0 := by
  simp [gate, sub_eq_zero, apply_ite]

private theorem gate_fin (i j : Fin n) : gate i.val j.val = if i = j then 1 else 0 := by
  simp [gate_eq, Fin.ext_iff.symm]

private def ownerCheck (nodes : Nat) (p : Tensor (Flags count)) (o : Coord [count]) : ℝ :=
  ∑ u : Coord [count], ∑ v : Coord [nodes], gate (p u) (v 0).val * gate (o 0).val (u 0).val

private theorem ownerCheck_eval (p : Tensor (Flags count)) (i : Fin count) :
    ownerCheck nodes p (vecCoord i) = if (decodeNode nodes (p (vecCoord i))).isSome then 1 else 0 := by
  unfold ownerCheck
  simp_rw [sumVector]
  change (∑ j : Fin count, ∑ ν : Fin nodes, gate (p (vecCoord j)) ν.val * gate i j) = _
  simp_rw [← Finset.sum_mul]
  simp only [gate_fin, mul_ite, mul_zero, mul_one, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp only [gate_eq, ← decodeNode_eq_some]
  cases decodeNode nodes (p (vecCoord i)) with
  | none => simp
  | some ν => simp only [Option.some.injEq, Option.isSome_some, ite_true, Finset.sum_ite_eq, Finset.mem_univ]

theorem topology_parent (root : Fin nodes) (d : AssemblyTables nodes leaves cols width) (ν : Fin nodes) :
    ((topology nodes leaves cols root).eval d.topologyArgs).get .here (vecCoord ν) =
      if ν = root then (if d.parent (vecCoord ν) = -1 then 1 else 0)
      else (if (decodeNode nodes (d.parent (vecCoord ν))).isSome then 1 else 0) := by
  change (∑ u : Coord [nodes], ∑ v : Coord [nodes],
    (gate ν.val root.val * gate (d.parent u) (-1) +
      (1 - gate ν.val root.val) * ownerCheck nodes d.parent v) * gate ν.val (u 0).val *
      gate ν.val (v 0).val) = _
  simp_rw [sumVector]
  change (∑ i : Fin nodes, ∑ j : Fin nodes,
    (gate ν.val root.val * gate (d.parent (vecCoord i)) (-1) +
      (1 - gate ν.val root.val) * ownerCheck nodes d.parent (vecCoord j)) * gate ν.val i.val *
      gate ν.val j.val) = _
  simp only [gate_fin, mul_ite, mul_zero, mul_one, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  by_cases h : ν = root <;> simp [h, gate_eq, ownerCheck_eval]

theorem topology_leaf (root : Fin nodes) (d : AssemblyTables nodes leaves cols width) (l : Fin leaves) :
    ((topology nodes leaves cols root).eval d.topologyArgs).get (.next .here) (vecCoord l) =
      if (decodeNode nodes (d.leafOwner (vecCoord l))).isSome then 1 else 0 :=
  ownerCheck_eval d.leafOwner l

theorem topology_column (root : Fin nodes) (d : AssemblyTables nodes leaves cols width) (c : Fin cols) :
    ((topology nodes leaves cols root).eval d.topologyArgs).get (.next (.next .here)) (vecCoord c) =
      if (decodeNode nodes (d.columnOwner (vecCoord c))).isSome then 1 else 0 :=
  ownerCheck_eval d.columnOwner c

structure ValidTopology (root : Fin nodes) (d : AssemblyTables nodes leaves cols width) : Prop where
  root_id : d.parent (vecCoord root) = -1
  parent_valid : ∀ ν, ν ≠ root → (decodeNode nodes (d.parent (vecCoord ν))).isSome
  leaf_valid : ∀ l, (decodeNode nodes (d.leafOwner (vecCoord l))).isSome
  column_valid : ∀ c, (decodeNode nodes (d.columnOwner (vecCoord c))).isSome

private theorem positive_flag (P : Prop) [Decidable P] : (0 : ℝ) < (if P then 1 else 0) ↔ P := by
  split <;> simp_all

private theorem vec_eq (u : Coord [n]) : u = vecCoord (n:=n) (u 0) := by
  funext j
  exact Fin.cases rfl (fun j => Fin.elim0 j) j

/-- The topology map rejects invalid owner IDs and accepts -1 only at the root. -/
theorem topology_iff (root : Fin nodes) (d : AssemblyTables nodes leaves cols width) :
    allPositive [[nodes],[leaves],[cols]] ((topology nodes leaves cols root).eval d.topologyArgs) ↔
      ValidTopology root d := by
  have checks (out : Tuple Tensor [Vec nodes, Vec leaves, Vec cols]) :
      allPositive [[nodes],[leaves],[cols]] out ↔
        (∀ u, 0 < out.get .here u) ∧ (∀ u, 0 < out.get (.next .here) u) ∧
        ∀ u, 0 < out.get (.next (.next .here)) u := by
    cases out with | cons parent out =>
    cases out with | cons leaf out =>
    cases out with | cons column out =>
    cases out
    simp only [allPositive, Tuple.get, and_true]
  rw [checks]
  constructor
  · rintro ⟨parent,leaf,column⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa only [topology_parent, ite_eq_left rfl, ite_true, positive_flag] using parent (vecCoord root)
    · intro ν hν
      simpa only [topology_parent, ite_eq_right hν, positive_flag] using parent (vecCoord ν)
    · intro l
      simpa only [topology_leaf, positive_flag] using leaf (vecCoord l)
    · intro c
      simpa only [topology_column, positive_flag] using column (vecCoord c)
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro u
      let ν : Fin nodes := u 0
      have hu : u = vecCoord ν := vec_eq u
      rw [hu, topology_parent]
      by_cases hν : ν = root
      · simp [hν, h.root_id]
      · simp [hν, h.parent_valid _ hν]
    · intro u
      let l : Fin leaves := u 0
      have hu : u = vecCoord l := vec_eq u
      rw [hu, topology_leaf, positive_flag]
      exact h.leaf_valid _
    · intro u
      let c : Fin cols := u 0
      have hu : u = vecCoord c := vec_eq u
      rw [hu, topology_column, positive_flag]
      exact h.column_valid _

private def contribution (owners : Tensor (Flags count)) (forms : Tensor (Forms count width))
    (o : Coord [nodes,width,width]) : ℝ :=
  ∑ u : Coord [count], ∑ v : Coord [count,width,width],
    gate (o 0).val (owners u) * forms v * gate (u 0).val (v 0).val *
      gate (o 1).val (v 1).val * gate (o 2).val (v 2).val

private theorem contribution_eval (owners : Tensor (Flags count)) (forms : Tensor (Forms count width))
    (ν : Fin nodes) (i j : Fin width) :
    contribution owners forms (formCoord ν i j) =
      ∑ k : Fin count, if decodeNode nodes (owners (vecCoord k)) = some ν
        then forms (formCoord k i j) else 0 := by
  unfold contribution
  simp_rw [sumVector, sumForms]
  change (∑ k : Fin count, ∑ l : Fin count, ∑ a : Fin width, ∑ b : Fin width,
    gate ν.val (owners (vecCoord k)) * forms (formCoord l a b) * gate k.val l.val *
      gate i.val a.val * gate j.val b.val) = _
  simp only [gate_fin, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp [gate_eq, eq_comm (a := (ν.val : ℤ)), ← decodeNode_eq_some, ite_mul]

theorem assemble_input (d : AssemblyTables nodes leaves cols width) (ν : Fin nodes) (i j : Fin width) :
    ((assemble nodes leaves cols width).eval d.assembleArgs).get .here (formCoord ν i j) =
      (∑ l : Fin leaves, if decodeNode nodes (d.leafOwner (vecCoord l)) = some ν
        then d.leaf (formCoord l i j) else 0) +
      (∑ μ : Fin nodes, if decodeNode nodes (d.parent (vecCoord μ)) = some ν
        then d.front (formCoord μ i j) else 0) := by
  change (∑ u : Coord [nodes,width,width], ∑ v : Coord [nodes,width,width],
    (contribution d.leafOwner d.leaf u + contribution d.parent d.front v) *
      gate ν.val (u 0).val * gate i.val (u 1).val * gate j.val (u 2).val *
      gate ν.val (v 0).val * gate i.val (v 1).val * gate j.val (v 2).val) = _
  simp_rw [sumForms]
  change (∑ μ : Fin nodes, ∑ a : Fin width, ∑ b : Fin width,
    ∑ ρ : Fin nodes, ∑ c : Fin width, ∑ e : Fin width,
      (contribution d.leafOwner d.leaf (formCoord μ a b) + contribution d.parent d.front (formCoord ρ c e)) *
        gate ν.val μ.val * gate i.val a.val * gate j.val b.val * gate ν.val ρ.val * gate i.val c.val *
        gate j.val e.val) = _
  simp [gate_fin, mul_ite, contribution_eval]

theorem assemble_column (d : AssemblyTables nodes leaves cols width) (ν : Fin nodes) (i : Fin width)
    (c : Fin cols) :
    ((assemble nodes leaves cols width).eval d.assembleArgs).get (.next .here) (formCoord ν i c) =
      if decodeNode nodes (d.columnOwner (vecCoord c)) = some ν then d.column (pairCoord i c) else 0 := by
  change (∑ u : Coord [cols], ∑ v : Coord [width,cols],
    gate ν.val (d.columnOwner u) * d.column v * gate c.val (u 0).val *
      gate i.val (v 0).val * gate c.val (v 1).val) = _
  simp_rw [sumVector, sumMatrix]
  change (∑ a : Fin cols, ∑ b : Fin width, ∑ e : Fin cols,
    gate ν.val (d.columnOwner (vecCoord a)) * d.column (pairCoord b e) * gate c.val a.val *
      gate i.val b.val * gate c.val e.val) = _
  simp only [gate_fin, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp [gate_eq, eq_comm (a := (ν.val : ℤ)), ← decodeNode_eq_some, ite_mul]

end
end AlpogeBuckmaster.Translation.SignedTree
