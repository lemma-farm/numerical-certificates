import Certificate.JoinedScalar
import Translation.HalfJoins

namespace AlpogeBuckmaster.Translation.JoinedScalar
open NumericalCertificates RealNode Splines
open Breakdown.CertCell.Instance (ChartScalar IsJoinedScalar)
noncomputable section

attribute [local irreducible] Region.Mem region

private theorem mem_of_check (rs : List (Region P T)) (last : Region P T)
    (w : Tensor P) (x : Tuple Tensor T) (h : (rs.foldr Region.inter last).Mem w x)
    (r : Region P T) (hr : r ∈ rs) : r.Mem w x := by
  induction rs with
  | nil => simp at hr
  | cons first tail ih =>
    have pass := (Region.inter_mem first (tail.foldr Region.inter last) w x).mp h
    rcases List.mem_cons.mp hr with e | hr
    · exact e ▸ pass.1
    · exact ih pass.2 hr

/-- At positive slack the combined region proves every join of the same
decoded scalar, including the validity of both meshes. -/
theorem isJoinedScalar_of_region (decay : ℕ) (t : Tensor (Vec (nt+1)))
    (xu : Tensor (Vec (nu+1))) (xl : Tensor (Vec (nl+1)))
    (u : Tensor (Coeffs nt nu dt du)) (l : Tensor (Coeffs nt nl dt dl))
    (pass : ∀ ε : ℝ, 0 < ε → (region nt nu nl dt du dl a).Mem t
      (.cons xu (.cons xl (.cons u (.cons l (.cons (fun _ => ε) .nil)))))) :
    IsJoinedScalar a (PlaneJoins.decode decay t xu xl u l) := by
  let test (ε : ℝ) : Tuple Tensor (Test nt nu nl dt du dl) :=
    .cons xu (.cons xl (.cons u (.cons l (.cons (fun _ => ε) .nil))))
  have check (r : Check nt nu nl dt du dl) (hr : r ∈ checks nt nu nl dt du dl a)
      (ε : ℝ) (he : 0 < ε) : r.Mem t (test ε) := by
    have h := pass ε he
    rw [region] at h
    exact mem_of_check (checks nt nu nl dt du dl a) ⟨[], .ret .nil⟩ t (test ε) h r hr
  have radialOK : MeshPass t := by
    intro ε he
    have h := check (radial nt nu nl dt du dl) (by simp [checks]) ε he
    simpa only [radial, axisCheck, Region.Mem, TensorMap.pipeMaps_eval] using! h
  have upperOK : MeshPass xu := by
    intro ε he
    have h := check (upperMesh nt nu nl dt du dl) (by simp [checks]) ε he
    simpa only [upperMesh, axisCheck, Region.Mem, TensorMap.pipeMaps_eval] using! h
  have lowerOK : MeshPass xl := by
    intro ε he
    have h := check (lowerMesh nt nu nl dt du dl) (by simp [checks]) ε he
    simpa only [lowerMesh, axisCheck, Region.Mem, TensorMap.pipeMaps_eval] using! h
  have upperInterior : HalfPass t xu u a := by
    intro ε he o ho
    have inList : upperJoins nt nu nl dt du dl o ∈ checks nt nu nl dt du dl a := by
      have hm := List.mem_map_of_mem (f := upperJoins nt nu nl dt du dl)
        (List.mem_range.mpr (Nat.lt_succ_of_le ho))
      simp [checks, hm]
    have h := check _ inList ε he
    unfold upperJoins interiorCheck Region.Mem at h
    simp only [TensorMap.pipeMaps_eval] at h
    exact ⟨h.1, h.2.1⟩
  have lowerInterior : HalfPass t xl l a := by
    intro ε he o ho
    have inList : lowerJoins nt nu nl dt du dl o ∈ checks nt nu nl dt du dl a := by
      have hm := List.mem_map_of_mem (f := lowerJoins nt nu nl dt du dl)
        (List.mem_range.mpr (Nat.lt_succ_of_le ho))
      simp [checks, hm]
    have h := check _ inList ε he
    unfold lowerJoins interiorCheck Region.Mem at h
    simp only [TensorMap.pipeMaps_eval] at h
    exact ⟨h.1, h.2.1⟩
  apply PlaneJoins.isJoinedScalar decay t xu xl u l
    (splineJoins t xu u radialOK upperOK upperInterior)
    (splineJoins t xl l radialOK lowerOK lowerInterior)
  intro ε he
  have h := check (plane nt nu nl dt du dl a) (by simp [checks]) ε he
  unfold plane Region.Mem at h
  simp only [TensorMap.pipeMaps_eval] at h
  exact h.1

/-- The decoder reads the same tables as the finite checker. The last
output of `unpack` is the test slack, which the scalar decoder ignores. -/
def decode (decay : ℕ) (w : Tensor (Packed nt nu nl dt du dl)) : ChartScalar :=
  let data := (unpack nt nu nl dt du dl).eval (.cons w (.cons (fun _ => 0) .nil))
  PlaneJoins.decode decay (data.get .here) (data.get (.next .here)) (data.get (.next (.next .here)))
    (data.get (.next (.next (.next .here)))) (data.get (.next (.next (.next (.next .here)))))

private theorem unpack_slack (w : Tensor (Packed nt nu nl dt du dl)) (ε : ℝ) :
    let data := (unpack nt nu nl dt du dl).eval (.cons w (.cons (fun _ => 0) .nil))
    (unpack nt nu nl dt du dl).eval (.cons w (.cons (fun _ => ε) .nil)) =
      .cons (data.get .here) (.cons (data.get (.next .here))
        (.cons (data.get (.next (.next .here))) (.cons (data.get (.next (.next (.next .here))))
          (.cons (data.get (.next (.next (.next (.next .here))))) (.cons (fun _ => ε) .nil))))) := rfl

/-- A single packed certificate witness supplies all fields of `IsJoinedScalar`. -/
theorem isJoinedScalar (decay : ℕ) (w : (certificate nt nu nl dt du dl a).witness) :
    IsJoinedScalar a (decode decay w.val) := by
  let data := (unpack nt nu nl dt du dl).eval (.cons w.val (.cons (fun _ => 0) .nil))
  change IsJoinedScalar a (PlaneJoins.decode decay (data.get .here) (data.get (.next .here))
    (data.get (.next (.next .here))) (data.get (.next (.next (.next .here))))
    (data.get (.next (.next (.next (.next .here))))))
  refine isJoinedScalar_of_region decay (data.get .here) (data.get (.next .here))
    (data.get (.next (.next .here))) (data.get (.next (.next (.next .here))))
    (data.get (.next (.next (.next (.next .here))))) ?_
  intro ε he
  let slack : Tuple Tensor [R0] := .cons (fun _ => ε) .nil
  have hp : (certificate nt nu nl dt du dl a).premise.Mem w.val slack := by
    unfold Region.Mem
    exact ⟨fun _ => he, trivial⟩
  have h := w.property slack hp
  unfold Region.Mem at h ⊢
  change allPositive (region nt nu nl dt du dl a).shapes
    (((unpack nt nu nl dt du dl).pipeMaps (region nt nu nl dt du dl a).residuals).eval
      (.cons w.val (.cons (fun _ => ε) .nil))) at h
  rw [TensorMap.pipeMaps_eval, unpack_slack] at h
  exact h

end
end AlpogeBuckmaster.Translation.JoinedScalar
