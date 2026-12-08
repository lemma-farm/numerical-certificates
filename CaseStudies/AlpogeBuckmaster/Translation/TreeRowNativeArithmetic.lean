import Translation.TreeCandidateGaugeProgram
import Translation.TreeRowNativeResidual
import Auxiliary.TreeRowReasonNormalResidual
import Auxiliary.TreeRowReasonPoly

namespace AlpogeBuckmaster.Translation.TreeRowNative
open NumericalCertificates RealNode ComplexNode
open TreeCandidate.Program TreeRowReason
open private liftCheck liftCheck_mem reads from Translation.TreeCandidateGaugeProgram
noncomputable section

/-- Read the finite coefficient comparison from three fixed views of the parent. -/
def polynomialRegion (scale : Values P (Vec terms)) (rows : Values P (Mat terms coeffs))
    (target : Values P (Vec coeffs)) : Region P (Tests width) :=
  liftCheck (ss := [[coeffs]]) (.cons scale (.cons rows (.cons target .nil)))
    (combinationResiduals terms coeffs)

theorem polynomialRegion_sound (scale : Values P (Vec terms)) (rows : Values P (Mat terms coeffs))
    (target : Values P (Vec coeffs)) (v : Tensor P)
    (pass : ∀ ε > 0, (polynomialRegion (width := width) scale rows target).Mem v (tests (fun _ => 0) ε)) :
    CombinationChecks (read scale v) (read rows v) (read target v) := by
  intro ε hp i
  have h := pass ε hp
  rw [polynomialRegion, liftCheck_mem] at h
  exact h.1 (vecCoord i)

/-- Every normal-row residual input uses a fixed view of the common parent. -/
structure NormalSources (P : TensorTy) (slaved terms : ℕ) where
  wanted : Values P (CVec slaved)
  degZero : Values P (CVec slaved)
  degOne : Values P (CVec slaved)
  right : Values P (CVec slaved)
  left : Values P (CVec slaved)
  vel : Values P (CMat terms slaved)
  coef : Values P (Vec terms)
  level : Values P R0
  azi : Values P R0
  lo : Values P R0
  hi : Values P R0
  loTest : Values P R0
  hiTest : Values P R0

private def NormalSources.args (m : NormalSources P slaved terms) : Tuple (Values P)
    [CVec slaved, CVec slaved, CVec slaved, CVec slaved, CVec slaved, CMat terms slaved, Vec terms,
      R0,R0,R0,R0,R0,R0] :=
  .cons m.wanted (.cons m.degZero (.cons m.degOne (.cons m.right (.cons m.left (.cons m.vel (.cons m.coef
    (.cons m.level (.cons m.azi (.cons m.lo (.cons m.hi (.cons m.loTest (.cons m.hiTest .nil))))))))))))

def NormalSources.decode (m : NormalSources P slaved terms) (v : Tensor P) :
    NormalResidualTables slaved terms where
  wanted := read m.wanted v
  degZero := read m.degZero v
  degOne := read m.degOne v
  right := read m.right v
  left := read m.left v
  vel := read m.vel v
  coef := read m.coef v
  level := read m.level v (fun i => Fin.elim0 i)
  azi := read m.azi v (fun i => Fin.elim0 i)
  lo := read m.lo v (fun i => Fin.elim0 i)
  hi := read m.hi v (fun i => Fin.elim0 i)
  loTest := read m.loTest v (fun i => Fin.elim0 i)
  hiTest := read m.hiTest v (fun i => Fin.elim0 i)

def NormalSources.region (m : NormalSources P slaved terms) (radial : Bool) :
    Region P (Tests width) :=
  liftCheck (ss := [[slaved]]) m.args (normalResidual slaved terms radial)

private theorem scalar_read (a : Values P R0) (v : Tensor P) :
    (fun _ => read a v (fun i => Fin.elim0 i)) = read a v := by
  funext o
  congr
  funext i
  exact Fin.elim0 i

private theorem positiveVec (out : Tuple Tensor [Vec count]) (h : allPositive [[count]] out) :
    ∀ o, 0 < out.get .here o := by
  cases out
  exact h.1

attribute [local irreducible] normalResidual

set_option maxHeartbeats 450000 in
theorem NormalSources.passes (m : NormalSources P slaved terms) (radial : Bool) (v : Tensor P)
    (pass : ∀ ε > 0, (m.region (width := width) radial).Mem v (tests (fun _ => 0) ε)) :
    NormalResidualChecks radial (m.decode v) := by
  intro ε hp o
  have h := pass ε hp
  rw [NormalSources.region, liftCheck_mem] at h
  have hArgs : (m.decode v).args ε = (reads v m.args).append (.cons (fun _ => ε) .nil) := by
    simp only [NormalResidualTables.args, NormalSources.decode, NormalSources.args, scalar_read,
      reads, Tuple.append]
  rw [hArgs]
  exact positiveVec _ h o

/-- The recurrence selects the target, corner, derivative, and moment rows by native addresses. -/
structure NormalRows {n : ℕ} (shift : RowShift.Layout n) (K : Fin n) (terms : ℕ) where
  wanted : CellCalculusRecord.NativeVar shift K
  degZero : CellCalculusRecord.NativeVar shift K
  degOne : CellCalculusRecord.NativeVar shift K
  right : Option (CellCalculusRecord.NativeVar shift K)
  left : Option (CellCalculusRecord.NativeVar shift K)
  vel : Fin terms → CellCalculusRecord.NativeVar shift K

/-- Select every normal recurrence row from the original tree embedding. -/
def NormalSources.ofPackedRows {n k : ℕ} {Q : TensorTy} {shift : RowShift.Layout n}
    {l : CellCalculusRecord.FiniteLayout Q shift k} (p : TreeCandidate.Static.Plan l)
    (tree : Values P p.Data) {K : Fin n} (r : NormalRows shift K terms)
    (coef : Values P (Vec terms)) (level azi lo hi loTest hiTest : Values P R0) :
    NormalSources P p.slaved terms :=
  let row := packedVector p tree K
  let zero := (partRow P p.slaved false none none).pipeMaps (singletonRow p.slaved)
  { wanted := row r.wanted
    degZero := row r.degZero
    degOne := row r.degOne
    right := (r.right.map row).getD zero
    left := (r.left.map row).getD zero
    vel := packedRows p tree K r.vel
    coef, level, azi, lo, hi, loTest, hiTest }

end
end AlpogeBuckmaster.Translation.TreeRowNative
