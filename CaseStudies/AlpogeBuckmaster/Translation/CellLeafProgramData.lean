import Certificate.CellLeafProgram
import Translation.CellLeafBoundsForms
import Translation.CellLeafData
import Translation.CellLeafMatrix
import Translation.CellLeafQuery

namespace AlpogeBuckmaster.Translation.CellLeafProgram
open NumericalCertificates RealNode ComplexNode
open CellLeafBounds (scalar mat vector triple)
open Breakdown.CellCert.CellAnalysis
noncomputable section

abbrev parameterTensor (q : Fin k → ℝ) : Tensor (Vec k) := fun u => q (u 0)

def sourceTests (q : Fin k → ℝ) (u v ε : ℝ) (S : Fin 3 → Fin 3 → ℂ) (V : Fin 3 → ℂ) :
    Tuple Tensor (Tests k) :=
  .cons (parameterTensor q) (.cons (scalar u) (.cons (scalar v) (.cons (scalar ε) (.cons (mat S) (.cons (vector V) .nil)))))

def pointSource (w : Tensor P) (q : Fin k → ℝ) (p : ℝ × ℝ) (rHat ε : ℝ)
    (S : Fin 3 → Fin 3 → ℂ) (V : Fin 3 → ℂ) : Tuple Tensor (Sources P k) :=
  .cons w (.cons (parameterTensor q) (.cons (scalar p.1) (.cons (scalar p.2) (.cons (scalar rHat)
    (.cons (scalar ε) (.cons (mat S) (.cons (vector V) .nil)))))))

theorem sources_eval (walls : TensorMap [P] [Vec 4]) (w : Tensor P) (q : Fin k → ℝ) (u v ε : ℝ)
    (S : Fin 3 → Fin 3 → ℂ) (V : Fin 3 → ℂ) :
    let K := CellLeafQuery.decodeBox walls w
    let p := CellLeafQuery.point K u v
    (sources walls).eval (.cons w (sourceTests q u v ε S V)) = pointSource w q p (CellScalars.rHat K p) ε S V := by
  intro K p
  simp only [sources, TensorMap.pairMaps_eval, TensorMap.pipeMaps_eval]
  change ((Tuple.cons w (.cons (parameterTensor q) .nil)).append
      ((CellLeafQuery.query walls).eval (.cons w (CellLeafQuery.seeds u v)))).append
      (.cons (scalar ε) (.cons (mat S) (.cons (vector V) .nil))) = _
  rw [CellLeafQuery.query_eval]
  rfl

private theorem singleton (x : Tuple Tensor [A]) : x = .cons (x.get .here) .nil := by
  cases x with | cons a tail => cases tail; rfl

theorem matrixAt_eval (s : CellLeaf.Layout P n) (w : Tensor P) (K : Fin n) (i : (s.mesh.cells K).resolved)
    (q : Fin k → ℝ) (p : ℝ × ℝ) (rHat ε : ℝ) (S : Fin 3 → Fin 3 → ℂ) (V : Fin 3 → ℂ) :
    (evaluateMatrix s k K i).eval (pointSource w q p rHat ε S V) =
      .cons (mat ((CellLeaf.decode s w K).localMatrix i.val p)) .nil := by
  let f := s.field K i
  let a := CellLeaf.projected f.coefficients w
  have hA : (CellLeaf.decode s w K).localMatrix i.val p = CellLeaf.matrixAt a p :=
    CellLeaf.localMatrix_of_mem s w K i.val i.property p
  have hcoeff : f.coefficients.eval (.cons w .nil) = .cons a .nil := singleton _
  simp only [evaluateMatrix, TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval]
  change (CellLeaf.evaluate f.dr f.dz).eval
    ((f.coefficients.eval (.cons w .nil)).append (.cons (scalar p.1) (.cons (scalar p.2) .nil))) = _
  rw [hcoeff,hA]
  change (CellLeaf.evaluate f.dr f.dz).eval (CellLeaf.matrixArgs a p) = _
  rw [singleton ((CellLeaf.evaluate f.dr f.dz).eval (CellLeaf.matrixArgs a p))]
  congr 1
  funext u
  have eta : pairCoord (u 0) (u 1) = u := by
    funext j
    exact Fin.cases rfl (Fin.cases rfl (fun l => Fin.elim0 l)) j
  erw [← eta]
  exact CellLeaf.evaluate_matrixAt a p (u 0) (u 1)

private theorem tripleSlice_eval (v : Tensor (Vec length)) (offset : ℕ) (fits : offset + 3 ≤ length) :
    (tripleSlice length offset).eval (.cons v .nil) =
      .cons (triple (v (vecCoord ⟨offset,by omega⟩)) (v (vecCoord ⟨offset+1,by omega⟩))
        (v (vecCoord ⟨offset+2,by omega⟩))) .nil := by
  let r : Tensor (Vec 3) := (ShiftEnclosure.slice (.here : Slot [Vec length] _) offset).eval (.cons v .nil)
  change Tuple.cons r .nil = _
  congr 1
  funext u
  let j : Fin 3 := u 0
  have eta : vecCoord j = u := by
    funext l
    exact Fin.cases rfl (fun q => Fin.elim0 q) l
  rw [← eta]
  have read := ShiftEnclosure.slice_packedEntry (.here : Slot [Vec length] _) (.cons v .nil) offset fits j
  change r (vecCoord j) = ShiftEnclosure.packedEntry v offset j.val at read
  rw [read,ShiftEnclosure.packedEntry,dite_eq_left (show offset+j.val < length by have := j.isLt; omega)]
  have indices (t : Fin 3) : v (vecCoord ⟨offset+t.val,by have := t.isLt; omega⟩) =
      ![v (vecCoord ⟨offset,by omega⟩),v (vecCoord ⟨offset+1,by omega⟩),v (vecCoord ⟨offset+2,by omega⟩)] t := by
    fin_cases t <;> rfl
  exact indices j

private theorem penalties_at (s : CellLeaf.Layout P n) (w : Tensor P) (K : Fin n) (i : (s.mesh.cells K).resolved)
    (q : Fin k → ℝ) (p : ℝ × ℝ) (rHat ε : ℝ) (S : Fin 3 → Fin 3 → ℂ) (V : Fin 3 → ℂ)
    (offset : ℕ) (fits : offset+3 ≤ 6) :
    let b := CellLeaf.penaltyVector s w K i.val
    (penaltyValues s k K i offset).eval (pointSource w q p rHat ε S V) =
      .cons (triple (b (vecCoord ⟨offset,by omega⟩)) (b (vecCoord ⟨offset+1,by omega⟩))
        (b (vecCoord ⟨offset+2,by omega⟩))) .nil := by
  intro b
  have read : (s.field K i).penalties.eval (.cons w .nil) = .cons b .nil :=
    (singleton _).trans (congrArg (fun v : Tensor (Vec 6) => Tuple.cons v .nil)
      (CellLeaf.penaltyVector_of_mem s w K i.val i.property).symm)
  simp only [penaltyValues,TensorMap.pipeMaps_eval]
  change (tripleSlice 6 offset).eval ((s.field K i).penalties.eval (.cons w .nil)) = _
  rw [read]
  exact tripleSlice_eval b offset fits

theorem lowPenalty_eval (s : CellLeaf.Layout P n) (w : Tensor P) (K : Fin n) (i : (s.mesh.cells K).resolved)
    (q : Fin k → ℝ) (p : ℝ × ℝ) (rHat ε : ℝ) (S : Fin 3 → Fin 3 → ℂ) (V : Fin 3 → ℂ) :
    let b := CellLeaf.decode s w K
    (penaltyValues s k K i 0).eval (pointSource w q p rHat ε S V) =
      .cons (triple (b.boxCurl i.val) (b.boxStrain i.val) (b.boxVelocity i.val)) .nil :=
  penalties_at s w K i q p rHat ε S V 0 (by decide)

theorem pairPenalty_eval (s : CellLeaf.Layout P n) (w : Tensor P) (K : Fin n) (i : (s.mesh.cells K).resolved)
    (q : Fin k → ℝ) (p : ℝ × ℝ) (rHat ε : ℝ) (S : Fin 3 → Fin 3 → ℂ) (V : Fin 3 → ℂ) :
    let b := CellLeaf.decode s w K
    (penaltyValues s k K i 3).eval (pointSource w q p rHat ε S V) =
      .cons (triple (b.boxPairCurl i.val) (b.boxPairStrain i.val) (b.boxPairVelocity i.val)) .nil :=
  penalties_at s w K i q p rHat ε S V 3 (by decide)

theorem absorb_eval (s : CellLeaf.Layout P n) (w : Tensor P) (K : Fin n) (i : (s.mesh.cells K).resolved)
    (q : Fin k → ℝ) (p : ℝ × ℝ) (rHat ε : ℝ) (S : Fin 3 → Fin 3 → ℂ) (V : Fin 3 → ℂ) :
    let b := CellLeaf.decode s w K
    (absorbValues s k K i).eval (pointSource w q p rHat ε S V) =
      .cons (triple (b.curlAbsorb i.val) (b.strainAbsorb i.val) (b.velocityAbsorb i.val)) .nil := by
  intro b
  let j : ((s.mesh.cells K).resolved.image WeightEnclosure.labelRepresentative) :=
    ⟨_,Finset.mem_image_of_mem WeightEnclosure.labelRepresentative i.property⟩
  let z := CellLeaf.floorVector s w K i.val
  have read : (s.floors K j).eval (.cons w .nil) = .cons z .nil :=
    (singleton _).trans (congrArg (fun v : Tensor (Vec 5) => Tuple.cons v .nil)
      (CellLeaf.floorVector_of_mem s w K i.val i.property).symm)
  simp only [absorbValues,TensorMap.pipeMaps_eval]
  change (tripleSlice 5 2).eval ((s.floors K j).eval (.cons w .nil)) = _
  rw [read]
  exact tripleSlice_eval z 2 (by decide)

theorem premise_iff (domain : Region P [Vec k]) (w : Tensor P) (q : Fin k → ℝ) (u v ε : ℝ)
    (S : Fin 3 → Fin 3 → ℂ) (V : Fin 3 → ℂ) :
    (premise domain).Mem w (sourceTests q u v ε S V) ↔ domain.Mem w (.cons (parameterTensor q) .nil) ∧ 0 < ε := by
  simp only [premise,Region.inter_mem]
  unfold Region.Mem
  simp only [TensorMap.pipeMaps_eval]
  let admitted := allPositive domain.shapes (domain.residuals.eval (.cons w (.cons (parameterTensor q) .nil)))
  change (admitted ∧ (∀ _ : Coord [], 0 < ε) ∧ True) ↔ admitted ∧ 0 < ε
  exact ⟨fun h => ⟨h.1,h.2.1 (fun l => Fin.elim0 l)⟩,fun h => ⟨h.1,fun _ => h.2,trivial⟩⟩

end
end AlpogeBuckmaster.Translation.CellLeafProgram
