import Translation.TreeGaugeDirectionMaps

namespace AlpogeBuckmaster.Translation.TreeGaugePhysical
open NumericalCertificates RealNode Breakdown.CertCell
open TreeCandidate TreeCandidate.Program
open ComplexNode (CMat)
open TreeGauge (CellVariable KernelTables)
open TreeCandidateGaugeProgram (treeAt kernelLayout)
open private variableDirection creditDirection varPartDirection varPartDirection_at from Translation.TreeGaugeKernel
open private partMap from Translation.TreeCandidateGaugeProgram
noncomputable section

variable {P : TensorTy} {D : CellLayerData k C e m} {R : CellCalculus.CellCalculusEntry D}
  {s : TreeCandidate.Layout R} {c : Packed.Codes s}

/-- The four complex direction views in the gauge residuals use the original
finite kernel tables, including the conjugate-class transport. -/
structure DirectionLinks (l : TreeCandidateGaugeProgram.Layout P s c) (w : Tensor P)
    (d : KernelTables (treeAt l w) s.rows l.variableCount s.slaved) : Prop where
  cell : ∀ K, Program.read (l.direction K) w = d.direction K
  variableDir : ∀ K, Program.read (l.variableDirection K) w = variableDirection d (kernelLayout l w) K
  credit : ∀ j, Program.read (l.credit j) w = creditDirection d (kernelLayout l w) j
  part : Program.read (partMap l) w = varPartDirection d (kernelLayout l w)

private theorem complex_ext {a b : Tensor (CMat rows cols)}
    (h : ∀ i j, a (pairCoord i j) = b (pairCoord i j)) : a = b := by
  funext o
  have ho : pairCoord (o 0) (o 1) = o := by
    funext j
    exact Fin.cases rfl (Fin.cases rfl (fun k => k.elim0)) j
  rw [← ho]
  exact h _ _

set_option maxHeartbeats 550000 in
theorem direction_links (l : TreeCandidateGaugeProgram.Layout P s c)
    (full : Queries P s.embeddingRows fullTerms s.keys) (slave : Queries P s.slaved slaveTerms s.keys)
    (address : ∀ K, Fin (l.variableCount K) → Fin s.keys) (w : Tensor P)
    (unique : Function.Injective s.dictionary) (hfull : FullDirections l full w)
    (hslave : SlavedDirections l slave w) :
    let L := withDirectionQueries l full slave address
    ∀ (d : KernelTables (treeAt L w) s.rows L.variableCount s.slaved)
      (row : ∀ K, CellVariable R K → (treeAt L w).Slaved → ℂ),
      d.Matches (kernelLayout L w) row → DirectionLinks L w d := by
  intro L d row matched
  constructor
  · intro K
    apply complex_ext
    intro i j
    have k := matched.direction K ((s.cellRow K).symm i) j
    change d.direction K (pairCoord (s.cellRow K ((s.cellRow K).symm i)) j) =
      (treeAt L w).gaugeDir K j ((s.cellRow K).symm i) at k
    rw [Equiv.apply_symm_apply] at k
    exact (cellDirection_at l full slave address w unique hfull K i j).trans k.symm
  · intro K
    apply complex_ext
    intro i j
    have k := matched.direction K (.inl (.inl ((l.variableRow K).symm i))) j
    exact (variableDirection_at l full slave address w unique hfull K i j).trans k.symm
  · intro p
    apply complex_ext
    intro i j
    have k := matched.direction (R.creditOwner p i) (.inl (.inl (R.creditCoord p i))) j
    exact (creditDirection_at l full slave address w unique hfull p i j).trans k.symm
  · apply complex_ext
    intro i j
    have h := varPartDirection_at matched i j
    exact (partDirection_at l full slave address w unique hslave i j).trans h.symm

end
end AlpogeBuckmaster.Translation.TreeGaugePhysical
