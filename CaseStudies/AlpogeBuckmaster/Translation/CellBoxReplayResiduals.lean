import Certificate.CellBoxReplay
import Translation.CellBoxReplayErrors
import Auxiliary.ModeCover
import Auxiliary.ShiftMesh

namespace AlpogeBuckmaster.Translation.CellBoxReplay

open NumericalCertificates RealNode Breakdown.CertCell CellCalculus
open ModeCover (scalarArgs args_positive weak_strict_args)

noncomputable section

def constantVector (bc : BoxConstants) : Tensor (Vec 4) :=
  fun o => ![bc.sourceWeight,bc.secondLength,bc.strainSlack,bc.orthWeight] (o 0)

def penaltyVector (T : LeafValues) (ι : CellMesh.Key) : Tensor (Vec 6) :=
  fun o => ![T.boxCurl ι,T.boxStrain ι,T.boxVelocity ι,
    T.boxPairCurl ι,T.boxPairStrain ι,T.boxPairVelocity ι] (o 0)

private def read (b : Tensor (Vec n)) (j : ℕ) (o : Coord []) : ℝ :=
  (ShiftEnclosure.readAt (.here : Slot [Vec n] _) j).eval (.cons b .nil) o

private theorem read_fin (b : Tensor (Vec n)) (j : Fin n) (o : Coord []) :
    read b j.val o = b (vecCoord j) := by
  unfold read
  rw [ShiftEnclosure.readAt_eval]
  simp [ShiftEnclosure.packedEntry, Tuple.get, j.isLt]

private theorem read_apply (b : Tensor (Vec n)) (j : ℕ) (hj : j < n) (o : Coord []) :
    read b j o = b (vecCoord ⟨j,hj⟩) :=
  read_fin b ⟨j,hj⟩ o

def signsArgs (bc : BoxConstants) (ε : ℝ) : Tuple Tensor [Vec 4,R0] :=
  .cons (constantVector bc) (scalarArgs [ε])

private theorem signs_eval (bc : BoxConstants) (ε : ℝ) :
    constantSigns.eval (signsArgs bc ε) =
      scalarArgs [bc.sourceWeight,bc.secondLength,ε+bc.strainSlack,bc.orthWeight] := by
  let b := constantVector bc
  let out : Tuple Tensor [R0,R0,R0,R0] := .cons (read b 0) (.cons (read b 1)
    (.cons (fun _ => ∑ a : Coord [], ∑ _ : Coord [], (ε+read b 2 a))
      (.cons (read b 3) .nil)))
  change out = _
  have e0 (o : Coord []) : read b 0 o = bc.sourceWeight := by
    simpa [b, constantVector, vecCoord] using read_apply (n := 4) b 0 (by decide) o
  have e1 (o : Coord []) : read b 1 o = bc.secondLength := by
    simpa [b, constantVector, vecCoord] using read_apply (n := 4) b 1 (by decide) o
  have e2 (o : Coord []) : read b 2 o = bc.strainSlack := by
    simpa [b, constantVector, vecCoord] using read_apply (n := 4) b 2 (by decide) o
  have e3 (o : Coord []) : read b 3 o = bc.orthWeight := by
    simpa [b, constantVector, vecCoord] using read_apply (n := 4) b 3 (by decide) o
  simp [out, show read b 0 = fun _ => bc.sourceWeight from funext e0,
    show read b 1 = fun _ => bc.secondLength from funext e1, e2,
    show read b 3 = fun _ => bc.orthWeight from funext e3, scalarArgs, Coord]

theorem signs_of_checks (bc : BoxConstants) (h : ∀ ε : ℝ, 0 < ε →
    allPositive [[],[],[],[]] (constantSigns.eval (signsArgs bc ε))) :
    0 < bc.sourceWeight ∧ 0 < bc.secondLength ∧ 0 ≤ bc.strainSlack ∧ 0 < bc.orthWeight := by
  let o : Coord [] := fun i => Fin.elim0 i
  have check (ε : ℝ) (he : 0 < ε) :
      (0 < bc.sourceWeight ∧ 0 < bc.secondLength ∧ 0 < ε+bc.strainSlack ∧ 0 < bc.orthWeight) := by
    have f := h ε he
    rw [signs_eval] at f
    exact ⟨f.1 o,f.2.1 o,f.2.2.1 o,f.2.2.2.1 o⟩
  obtain ⟨h0,h1,_,h3⟩ := check 1 zero_lt_one
  exact ⟨h0,h1,(nonnegative_iff_positive_slack _).2 fun ε he =>
    by simpa only [add_comm] using (check ε he).2.2.1,h3⟩

theorem rowSign_of_checks (r : ℝ) (h : ∀ ε : ℝ, 0 < ε →
    allPositive [[]] (rowSign.eval (scalarArgs [r,ε]))) : 0 ≤ r := by
  apply (nonnegative_iff_positive_slack r).2
  intro ε hε
  have tested := (h ε hε).1 (fun j => Fin.elim0 j)
  change 0 < ∑ _ : Coord [], ∑ _ : Coord [], (ε+r) at tested
  simpa [Coord, add_comm] using tested

def modeArgs (bc : BoxConstants) (err : ModelErrors) (T : LeafValues) (ι : CellMesh.Key) (ε : ℝ) :
    Tuple Tensor [Vec 4,Vec 5,Vec 6,R0,R0] :=
  .cons (constantVector bc) (.cons (errorVector err) (.cons (penaltyVector T ι)
    (scalarArgs [bc.rowWeight ι,ε])))

def staticDifferences (bc : BoxConstants) (err : ModelErrors) (T : LeafValues) (ι : CellMesh.Key)
    (tested : Bool) (t : ℤ) : List ℝ :=
  [T.boxCurl ι-2*bc.sourceWeight*err.velocity^2,
   T.boxStrain ι-bc.strainSlack,
   T.boxVelocity ι-(2*bc.sourceWeight*err.vorticity^2+
     (if tested then bc.rowWeight ι*(2*Real.pi*(t : ℝ)*err.periodInverse)^2 else 0)),
   T.boxPairCurl ι-err.strain,
   T.boxPairStrain ι-3/(2*Real.sqrt 2)*err.vorticityGrad*bc.secondLength]

private theorem boxMargins_eval (bc : BoxConstants) (err : ModelErrors) (T : LeafValues)
    (ι : CellMesh.Key) (tested : Bool) (t : ℤ) (ε : ℝ) :
    (boxMargins tested t).eval (modeArgs bc err T ι ε) =
      scalarArgs ((staticDifferences bc err T ι tested t).map (ε + ·)) := by
  let b := constantVector bc
  let e := errorVector err
  let l := penaltyVector T ι
  let row (v : ℝ) := if tested then bc.rowWeight ι*(2*Real.pi*(t : ℝ)*v)^2 else 0
  let result : List ℝ :=
    [(∑ p : Coord [], ∑ s : Coord [], ∑ v : Coord [], ∑ _ : Coord [],
        (ε+(read l 0 p-2*read b 0 s*(read e 0 v)^2))),
     (∑ p : Coord [], ∑ s : Coord [], ∑ _ : Coord [], (ε+(read l 1 p-read b 2 s))),
     (∑ p : Coord [], ∑ s : Coord [], ∑ c : Coord [], ∑ _ : Coord [], ∑ f : Coord [], ∑ _ : Coord [],
        (ε+(read l 2 p-(2*read b 0 s*(read e 1 c)^2+row (read e 4 f))))),
     (∑ p : Coord [], ∑ s : Coord [], ∑ _ : Coord [], (ε+(read l 3 p-read e 2 s))),
     (∑ p : Coord [], ∑ g : Coord [], ∑ s : Coord [], ∑ _ : Coord [],
        (ε+(read l 4 p-3/(2*Real.sqrt 2)*read e 3 g*read b 1 s)))]
  have evaluated : (boxMargins tested t).eval (modeArgs bc err T ι ε) = scalarArgs result := by
    cases tested <;> rfl
  rw [evaluated]
  congr 1
  simp [result,row,staticDifferences,b,e,l,read_apply,constantVector,errorVector,penaltyVector,Coord,vecCoord]

theorem boxMargins_of_checks (bc : BoxConstants) (err : ModelErrors) (T : LeafValues)
    (ι : CellMesh.Key) (tested : Bool) (t : ℤ)
    (h : ∀ ε : ℝ, 0 < ε → allPositive [[],[],[],[],[]]
      ((boxMargins tested t).eval (modeArgs bc err T ι ε))) :
    2*bc.sourceWeight*err.velocity^2 ≤ T.boxCurl ι ∧
      bc.strainSlack ≤ T.boxStrain ι ∧
      2*bc.sourceWeight*err.vorticity^2 +
        (if tested then bc.rowWeight ι*(2*Real.pi*(t : ℝ)*err.periodInverse)^2 else 0) ≤ T.boxVelocity ι ∧
      err.strain ≤ T.boxPairCurl ι ∧
      3/(2*Real.sqrt 2)*err.vorticityGrad*bc.secondLength ≤ T.boxPairStrain ι := by
  have hh := (weak_strict_args (staticDifferences bc err T ι tested t) []).1 (by
    intro ε he
    change allPositive [[],[],[],[],[]]
      (scalarArgs ((staticDifferences bc err T ι tested t).map (ε + ·)))
    rw [← boxMargins_eval]
    exact h ε he)
  simpa [staticDifferences, sub_nonneg] using hh.1

def pointArgs (err : ModelErrors) (T : LeafValues) (ι : CellMesh.Key) (len ε : ℝ) :
    Tuple Tensor [Vec 5,Vec 6,R0,R0] :=
  .cons (errorVector err) (.cons (penaltyVector T ι) (scalarArgs [len,ε]))

private theorem pairVelocity_eval (err : ModelErrors) (T : LeafValues) (ι : CellMesh.Key) (len ε : ℝ)
    (o : Coord []) :
    (pairVelocityMargin.eval (pointArgs err T ι len ε)).get .here o =
      ε+(T.boxPairVelocity ι-3/(2*Real.sqrt 2)*err.vorticityGrad/len) := by
  change (∑ p : Coord [], ∑ g : Coord [], ∑ _ : Coord [], ∑ _ : Coord [],
    (ε+(read (penaltyVector T ι) 5 p-3/(2*Real.sqrt 2)*read (errorVector err) 3 g/len))) = _
  have hp (a : Coord []) : read (penaltyVector T ι) 5 a = T.boxPairVelocity ι := by
    simpa [penaltyVector, vecCoord] using read_apply (n := 6) (penaltyVector T ι) 5 (by decide) a
  have hg (a : Coord []) : read (errorVector err) 3 a = err.vorticityGrad := by
    simpa [errorVector, vecCoord] using read_apply (n := 5) (errorVector err) 3 (by decide) a
  simp [Coord, hp, hg]

theorem pairVelocity_of_checks (err : ModelErrors) (T : LeafValues) (ι : CellMesh.Key) (len : ℝ)
    (h : ∀ ε : ℝ, 0 < ε → allPositive [[]] (pairVelocityMargin.eval (pointArgs err T ι len ε))) :
    3/(2*Real.sqrt 2)*err.vorticityGrad/len ≤ T.boxPairVelocity ι := by
  apply sub_nonneg.mp
  apply (nonnegative_iff_positive_slack _).2
  intro ε hε
  let o : Coord [] := fun j => Fin.elim0 j
  have tested : 0 < (pairVelocityMargin.eval (pointArgs err T ι len ε)).get .here o := (h ε hε).1 o
  rw [pairVelocity_eval] at tested
  simpa only [add_comm] using tested

end
end AlpogeBuckmaster.Translation.CellBoxReplay
