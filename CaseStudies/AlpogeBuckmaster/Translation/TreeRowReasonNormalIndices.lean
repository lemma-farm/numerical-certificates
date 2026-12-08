import PaperDefinitions

namespace AlpogeBuckmaster.Translation.TreeRowReason
open Breakdown.CertCell Assembly CellCalculus
open Breakdown.CellCert.CellFormula

variable {D : CellLayerData k C nE nM} {R : CellCalculusEntry D} {T : TreeEntry D R}
variable {K : Fin D.mesh.count}

abbrev normalLayout (R : CellCalculusEntry D) (K : Fin D.mesh.count)
    (d : CellVar D.mesh K (R.layouts K)) : CellLayout :=
  (R.layouts K).layout d.1.1

/-- Mode, side, and test degree on the actual layout of the proposed normal row. -/
structure NormalChoice (d : CellVar D.mesh K (R.layouts K)) where
  mode : (normalLayout R K d).modes
  side : Fin (normalLayout R K d).segCount
  degree : Fin ((normalLayout R K d).degSide + 1)

variable {d : CellVar D.mesh K (R.layouts K)}

def NormalChoice.segment (q : NormalChoice (R:=R) (K:=K) d) : FaceSegment :=
  (normalLayout R K d).segment q.side

def NormalChoice.gradientComponent (q : NormalChoice (R:=R) (K:=K) d) : Fin 3 :=
  if q.segment.radial then 0 else 2

def NormalChoice.velocityComponent (q : NormalChoice (R:=R) (K:=K) d) : Fin 3 :=
  if q.segment.radial then 2 else 0

def NormalChoice.cornerSource (q : NormalChoice (R:=R) (K:=K) d)
    (c : Fin (normalLayout R K d).cornerCount) (a : Fin 3) : CellVar D.mesh K (R.layouts K) :=
  ⟨d.1, CellDatum.cornerVelocity q.mode c a⟩

def NormalChoice.degreeSource (q : NormalChoice (R:=R) (K:=K) d) (a : Fin 3) :
    CellVar D.mesh K (R.layouts K) :=
  ⟨d.1, CellDatum.sideVelocity q.mode q.side a q.degree.castSucc⟩

def NormalChoice.momentSource (q : NormalChoice (R:=R) (K:=K) d)
    (h : pdeg + 1 ≤ (normalLayout R K d).degSide + 2) (i : Fin (pdeg+1)) (a : Fin 3) :
    CellVar D.mesh K (R.layouts K) :=
  ⟨d.1, CellDatum.sideVelocity q.mode q.side a (i.castLE h)⟩

def AvailableBefore (W : RowEntry D R T) (K : Fin D.mesh.count)
    (target source : CellVar D.mesh K (R.layouts K)) : Prop :=
  W.rank K source < W.rank K target ∧ ¬ (W.reason K source).IsUnused

/-- Read ranks and reason tags at the exact native row indices used by the normal identity. -/
structure NormalIndexChecks (W : RowEntry D R T) (q : NormalChoice (R:=R) (K:=K) d) (pdeg : ℕ) : Prop where
  datum : d.2 = CellDatum.sideGradient q.mode q.side q.gradientComponent q.degree
  degree_bound : pdeg + 1 ≤ (normalLayout R K d).degSide + 2
  corner_available : ∀ (e : Fin 2) (c : Fin (normalLayout R K d).cornerCount),
    (normalLayout R K d).segEnd q.side e = some c → ∀ a, AvailableBefore W K d (q.cornerSource c a)
  degree_available : ∀ a, AvailableBefore W K d (q.degreeSource a)
  moment_available : ∀ (i : Fin (pdeg+1)) a, AvailableBefore W K d (q.momentSource degree_bound i a)

theorem NormalIndexChecks.cornerReady {W : RowEntry D R T} {q : NormalChoice (R:=R) (K:=K) d}
    {pdeg : ℕ} (h : NormalIndexChecks W q pdeg) (e : Fin 2) (c : Fin (normalLayout R K d).cornerCount)
    (he : (normalLayout R K d).segEnd q.side e = some c) : W.cornerReady K d q.mode c :=
  h.corner_available e c he

theorem NormalIndexChecks.velReady {W : RowEntry D R T} {q : NormalChoice (R:=R) (K:=K) d}
    {pdeg : ℕ} (h : NormalIndexChecks W q pdeg) :
    ∀ a : Fin 3, W.velReady K d q.mode q.side a q.degree ∧
      ∀ i ∈ Finset.range (pdeg+1), W.velReady K d q.mode q.side a i := by
  intro a
  refine ⟨⟨q.degree.castSucc.isLt, h.degree_available a⟩, ?_⟩
  intro i hi
  let j : Fin (pdeg+1) := ⟨i, Finset.mem_range.mp hi⟩
  exact ⟨(j.castLE h.degree_bound).isLt, h.moment_available j a⟩

end AlpogeBuckmaster.Translation.TreeRowReason
