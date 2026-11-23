import Certificate.InstanceDataFrames
import Auxiliary.CellRows
import NumericalCertificates.Auxiliary

namespace AlpogeBuckmaster.Translation.InstanceData
open NumericalCertificates ComplexNode
noncomputable section

def frameAt (f : FrameLayout width k n) (w : Tensor (CVec width))
    (q : Fin k → ℝ) (i : Fin n) : ℝ :=
  (w (vecCoord (f i (Fin.last k)))).re +
    ∑ j : Fin k, (w (vecCoord (f i j.castSucc))).re * q j

private theorem member_pass (rs : List (Region P T)) (r : Region P T) (w : Tensor P) (xs : Tuple Tensor T)
    (h : (rs.foldr Region.inter r).Mem w xs) : ∀ a ∈ rs, a.Mem w xs := by
  induction rs with
  | nil => simp
  | cons a rest ih =>
    obtain ⟨ha, ht⟩ := (Region.inter_mem _ _ _ _).mp h
    intro b hb
    rcases List.mem_cons.mp hb with rfl|hb
    · exact ha
    · exact ih ht b hb

private theorem coefficient_flip (f : FrameLayout width k n) (mirror : Equiv.Perm (Fin n))
    (w : (frameCertificate f mirror).witness) (i : Fin n) (j : Fin (k+1)) :
    (w.val (vecCoord (f (mirror i) j))).re = -(w.val (vecCoord (f i j))).re := by
  let a := (w.val (vecCoord (f i j))).re
  let b := (w.val (vecCoord (f (mirror i) j))).re
  suffices a+b = 0 by linarith
  by_contra ne
  let ε := |a+b|
  let xs : Tuple Tensor [R0] := .cons (fun _ => ε) .nil
  have pre : (frameCertificate f mirror).premise.Mem w.val xs :=
    ⟨fun _ => abs_pos.mpr ne,trivial⟩
  have checked := member_pass (framePairs f mirror) _ _ _ (w.property xs pre)
  have mem : framePair (f i j) (f (mirror i) j) ∈ framePairs f mirror :=
    List.mem_flatMap.mpr ⟨i,List.mem_finRange i,List.mem_map.mpr ⟨j,List.mem_finRange j,rfl⟩⟩
  have h := (checked _ mem).1 (fun t => Fin.elim0 t)
  let u := (CellRows.endpoint (.here : Slot [CVec width,R0] _) (f i j)).eval (.cons w.val xs)
  let v := (CellRows.endpoint (.here : Slot [CVec width,R0] _) (f (mirror i) j)).eval (.cons w.val xs)
  change 0 < ∑ x : Coord [], ∑ y : Coord [], ∑ _ : Coord [],
      (ε - Real.sqrt ((u x+v y)^2)) at h
  have hu (x : Coord []) : u x = a := CellRows.endpoint_eval _ _ _ _
  have hv (x : Coord []) : v x = b := CellRows.endpoint_eval _ _ _ _
  simp [Coord, hu, hv, Real.sqrt_sq_eq_abs, ε] at h

theorem frame_flip (f : FrameLayout width k n) (mirror : Equiv.Perm (Fin n))
    (w : (frameCertificate f mirror).witness) (q : Fin k → ℝ) (i : Fin n) :
    frameAt f w.val q (mirror i) = -frameAt f w.val q i := by
  simp only [frameAt, coefficient_flip f mirror w i, neg_mul, Finset.sum_neg_distrib, neg_add_rev]
  exact add_comm _ _

end
end AlpogeBuckmaster.Translation.InstanceData
