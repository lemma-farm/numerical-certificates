import Certificate.AssemblyCouplingPacked
import Translation.AssemblyCellLayer
import Translation.AssemblyGamma
import Translation.AssemblyPotential
import Batteries.Tactic.OpenPrivate

namespace AlpogeBuckmaster.Translation.AssemblyCouplingPacked
open NumericalCertificates RealNode ComplexNode
open Breakdown.CertCell CellCalculus Assembly AssemblyCellBlocks
open TreeCandidate.Packed (fieldOffset complexMatrix realVector realMatrix)
open private gramCoord from Translation.AssemblyGamma
noncomputable section

variable {D : CellLayerData k C nE nM} {R : CellCalculusEntry D}

abbrev CodeTable (L : Axes D R) := ∀ K, Codes (Fintype.card (L.cell K).modes)

/-- Each cell projects one numerical block from the shared candidate. -/
structure Layout (P : TensorTy) (L : Axes D R) where
  codes : CodeTable L
  data : ∀ K, TensorMap [P] [Data (L.cell K).vars (Fintype.card (L.cell K).modes) (codes K).groups k]

private def cellWidth (L : Axes D R) (c : CodeTable L) (K : Fin D.mesh.count) : ℕ :=
  (fields (L.cell K).vars (Fintype.card (L.cell K).modes) (c K).groups k).sum

def width (L : Axes D R) (c : CodeTable L) : ℕ :=
  ((List.finRange D.mesh.count).map (cellWidth L c)).sum

/-- Keep the existing parent prefix and put the new cells consecutively after it. -/
def packedLayout (L : Axes D R) (c : CodeTable L) (base : ℕ) :
    Layout (CVec (base + width L c)) L where
  codes := c
  data K := slice (base + (((List.finRange D.mesh.count).take K.val).map (cellWidth L c)).sum)

private def read (m : TensorMap [P] [Q]) (w : Tensor P) : Tensor Q :=
  (m.eval (.cons w .nil)).get .here

private theorem complexAt (w : Tensor (CVec total)) (a : Fin total) :
    (∑ u : Coord [total], ((((if (u 0).val - (a.val : ℤ) = 0 then 1 else 0 : ℤ) : ℝ) : ℂ) * w u)) =
      w (vecCoord a) := by
  rw [sumVector, Finset.sum_eq_single a]
  · simp [vecCoord]
  · intro j _ hj
    have h : (j.val : ℤ) ≠ a.val := by
      exact_mod_cast (fun e => hj (Fin.ext e) : j.val ≠ a.val)
    simp [vecCoord, sub_eq_zero, h]
  · simp

theorem slice_eval (offset : ℕ) (w : Tensor (CVec total))
    (i : Fin (fields vars modes groups k).sum) (hi : offset + i.val < total) :
    read (slice (vars := vars) (modes := modes) (groups := groups) (k := k) offset) w (vecCoord i) =
      w (vecCoord ⟨offset + i.val, hi⟩) := by
  change (∑ u : Coord [total], ((((if (u 0).val - ((offset : ℤ) + i.val) = 0 then
    1 else 0 : ℤ) : ℝ) : ℂ) * w u)) = _
  rw [← Nat.cast_add]
  exact complexAt w ⟨offset + i.val, hi⟩

theorem gammaMatrices_eval (offset : ℕ) (w : Tensor (CVec total))
    (u : Coord [modes, k+k, k+k])
    (h : offset + ((u 0).val * (k+k) + (u 1).val) * (k+k) + (u 2).val < total) :
    read (gammaMatrices (modes := modes) (k := k) offset) w u =
      w (vecCoord ⟨offset + ((u 0).val * (k+k) + (u 1).val) * (k+k) + (u 2).val, h⟩) := by
  let a : Fin total := ⟨_, h⟩
  have ha : (offset : ℤ) + ((u 0).val * ((k+k : ℕ) : ℤ) + (u 1).val) * ((k+k : ℕ) : ℤ) + (u 2).val =
      (a.val : ℤ) := by simp [a]
  change (∑ v : Coord [total], ((((if (v 0).val - ((offset : ℤ) +
    ((u 0).val * ((k+k : ℕ) : ℤ) + (u 1).val) * ((k+k : ℕ) : ℤ) + (u 2).val) = 0 then
    1 else 0 : ℤ) : ℝ) : ℂ) * w v)) = _
  rw [ha]
  exact complexAt w a

def Layout.offset {L : Axes D R} (l : Layout P L) (K : Fin D.mesh.count) (i : ℕ) : ℕ :=
  fieldOffset 0 (fields (L.cell K).vars (Fintype.card (L.cell K).modes) (l.codes K).groups k) i

def Layout.cell {L : Axes D R} (l : Layout P L) (w : Tensor P) (K : Fin D.mesh.count) :
    Tensor (Data (L.cell K).vars (Fintype.card (L.cell K).modes) (l.codes K).groups k) :=
  read (l.data K) w

def selected (s : CellAxes) (flag : Fin (Fintype.card s.modes) → Bool) : Finset Label :=
  s.modes.filter fun ι => s.lookup flag ι

theorem mem_selected (s : CellAxes) (flag : Fin (Fintype.card s.modes) → Bool) (ι : Label) :
    ι ∈ selected s flag ↔ ∃ h : ι ∈ s.modes, flag (s.modeIndex ⟨ι, h⟩) = true := by
  simp only [selected, Finset.mem_filter]
  constructor
  · rintro ⟨h, hflag⟩
    exact ⟨h, s.lookup_of_mem flag ι h ▸ hflag⟩
  · rintro ⟨h, hflag⟩
    exact ⟨h, (s.lookup_of_mem flag ι h).symm ▸ hflag⟩

def potential {L : Axes D R} (l : Layout P L) (w : Tensor P) (K : Fin D.mesh.count) :
    PotentialData (CellVars D R K) :=
  let c := l.codes K
  let v := l.cell w K
  let o := l.offset K
  let scalars : Tensor (Vec 12) := read (realVector (o 2)) v
  let balances : Tensor (Mat (Fintype.card (L.cell K).modes) 2) := read (realMatrix (o 3)) v
  let groups : Tensor (Mat c.groups 6) := read (realMatrix (o 4)) v
  let g (i : Fin c.groups) (j : Fin 6) := groups (pairCoord i j)
  let a (j : Fin 12) := scalars (vecCoord j)
  let harmonics i := selected (L.cell K) (c.groupHarmonics i)
  { couplingModel := AssemblyPotential.couplingAt D K
    bandProjection := decodeSquare (L.var K) (read (complexMatrix (o 0)) v)
    portForm := decodeSquare (L.var K) (read (complexMatrix (o 1)) v)
    groupCount := c.groups
    groupModes := fun i => selected (L.cell K) (c.groupModes i)
    groupStrain := fun i => g i 0
    groupGrad := fun i => g i 1
    groupBalance := fun i => g i 2
    groupWave := fun i => AssemblyPotential.waveEntryOf D K (harmonics i) (c.groupShift i)
      (g i 0) (g i 1) (g i 2) (a 0)
    groupPartners := fun i => selected (L.cell K) (c.groupPartners i)
    rowPartners := fun i => selected (L.cell K) (c.rowPartners i)
    groupVel := fun i => g i 3
    groupHarmonics := harmonics
    groupKappa := fun i => g i 4
    groupShift := c.groupShift
    groupCurl := fun i => g i 5
    length := a 0
    epsLength := a 1
    epsStrain := a 2
    epsGrad := a 3
    strainBalance := realColumn (L.cell K) balances 0
    velBalance := realColumn (L.cell K) balances 1
    harmonicLabels := selected (L.cell K) c.harmonicLabels
    highStrain := a 4
    highGrad := a 5
    youngCurl := a 6
    youngStrain := a 7
    youngVel := a 8
    longStrain := a 9
    longGrad := a 10
    longBalance := a 11
    longCut := c.longCut }

def gammaTable {L : Axes D R} (l : Layout P L) (w : Tensor P) (K : Fin D.mesh.count) :
    AssemblyGamma.GammaTable (Fintype.card (L.cell K).modes) k where
  active := fun u => if (l.codes K).gammaModes (u 0) then 1 else 0
  weight := read (realVector (l.offset K 5)) (l.cell w K)
  gram := read (gammaMatrices (l.offset K 6)) (l.cell w K)

def decode {L : Axes D R} (l : Layout P L) (w : Tensor P) : CouplingEntries D R where
  potential := potential l w
  pairing := AssemblyGamma.decodePairing L (gammaTable l w)

theorem canonical {L : Axes D R} (l : Layout P L) (w : Tensor P) :
    AssemblyPotential.Canonical (decode l w) :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem gammaModes_eq {L : Axes D R} (l : Layout P L) (w : Tensor P) (K : Fin D.mesh.count) :
    ((decode l w).pairing K).gammaModes = selected (L.cell K) (l.codes K).gammaModes := by
  ext ι
  simp only [decode, AssemblyGamma.decodePairing, AssemblyGamma.decodeGamma, selected, Finset.mem_filter]
  by_cases h : ι ∈ (L.cell K).modes
  · cases e : (l.codes K).gammaModes ((L.cell K).modeIndex ⟨ι, h⟩) <;>
      simp [h, CellAxes.lookup_of_mem, gammaTable, vecCoord, e]
  · simp [h]

theorem gammaWeight_eq {L : Axes D R} (l : Layout P L) (w : Tensor P) (K : Fin D.mesh.count)
    (ι : Label) (h : ι ∈ (L.cell K).modes) :
    ((decode l w).pairing K).gammaWeight ι =
      (gammaTable l w K).weight (vecCoord ((L.cell K).modeIndex ⟨ι,h⟩)) :=
  (L.cell K).lookup_of_mem (fun j => (gammaTable l w K).weight (vecCoord j)) ι h

theorem gammaGram_eq {L : Axes D R} (l : Layout P L) (w : Tensor P) (K : Fin D.mesh.count)
    (ι : Label) (h : ι ∈ (L.cell K).modes) (i j : Fin k ⊕ Fin k) :
    ((decode l w).pairing K).gammaGram ι i j =
      (gammaTable l w K).gram (gramCoord ((L.cell K).modeIndex ⟨ι,h⟩) (finSumFinEquiv i) (finSumFinEquiv j)) :=
  (L.cell K).lookup_of_mem (fun a => (gammaTable l w K).gram
    (gramCoord a (finSumFinEquiv i) (finSumFinEquiv j))) ι h

theorem gamma_outside {L : Axes D R} (l : Layout P L) (w : Tensor P) (K : Fin D.mesh.count)
    (ι : Label) (h : ι ∉ (L.cell K).modes) :
    ((decode l w).pairing K).gammaWeight ι = 0 ∧ ((decode l w).pairing K).gammaGram ι = 0 := by
  constructor
  · exact (L.cell K).lookup_of_not_mem (fun j => (gammaTable l w K).weight (vecCoord j)) ι h
  · funext i j
    exact (L.cell K).lookup_of_not_mem (fun a => (gammaTable l w K).gram
      (gramCoord a (finSumFinEquiv i) (finSumFinEquiv j))) ι h

end
end AlpogeBuckmaster.Translation.AssemblyCouplingPacked

namespace AlpogeBuckmaster.Translation.AssemblyCellBlocks
open NumericalCertificates Breakdown.CertCell CellCalculus Assembly
noncomputable section

variable {D : CellLayerData k C nE nM} {R : CellCalculusEntry D} {T : TreeEntry D R}

/-- The coupling seed is a finite view of the candidate on the same cell axes. -/
structure PackedSeeds (P : TensorTy) (L : Axes D R) (T : TreeEntry D R) where
  actuatorClosed : ∀ i, (D.actuatorValues i).IsConjugateClosed D.mesh.box
  coupling : AssemblyCouplingPacked.Layout P L
  offModes : OffModeCover D
  exterior : ExteriorCover C nE nM
  farField : FarFieldValueSets
  rows : RowEntry D R T

def PackedSeeds.decode {L : Axes D R} (s : PackedSeeds P L T) (w : Tensor P) : Seeds D R T where
  actuatorClosed := s.actuatorClosed
  coupling := AssemblyCouplingPacked.decode s.coupling w
  offModes := s.offModes
  exterior := s.exterior
  farField := s.farField
  rows := s.rows

def decodePackedEntries (L : Axes D R) (w : Tables L) (s : PackedSeeds P L T) (p : Tensor P) :
    CellLayerEntries D R T :=
  decodeEntries L w (s.decode p)

theorem PackedSeeds.canonical {L : Axes D R} (w : Tables L) (s : PackedSeeds P L T) (p : Tensor P) :
    AssemblyPotential.Canonical (decodePackedEntries L w s p).coupling :=
  AssemblyCouplingPacked.canonical s.coupling p

theorem PackedSeeds.pairing_eq {L : Axes D R} (w : Tables L) (s : PackedSeeds P L T) (p : Tensor P) :
    (decodePackedEntries L w s p).coupling.pairing =
      AssemblyGamma.decodePairing L (AssemblyCouplingPacked.gammaTable s.coupling p) := rfl

end
end AlpogeBuckmaster.Translation.AssemblyCellBlocks
