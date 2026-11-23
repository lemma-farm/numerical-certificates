import Translation.TreeGaugePhysical
import Translation.TreeCandidateGauge
import Translation.TreeCandidateIntVector
import Translation.TreeGaugeDirections

namespace AlpogeBuckmaster.Translation.TreeGaugePhysical
open NumericalCertificates RealNode Breakdown.CertCell
open ComplexNode (CVec)
open Breakdown.CellCert.CellCoordinates TreeCandidate TreeCandidate.Program
open TreeGauge (PressureFace pressureZero)
open private intSum from Certificate.TreeCandidatePack
open private eval_intSum from Translation.TreeCandidateIntVector
open private lookup from NumericalCertificates.Real
open private dir_zero from Translation.TreeGaugeDirections
noncomputable section

abbrev Address (keys : ℕ) := (ℤ × ℤ) × Option (Fin keys)

def addressKey (dictionary : Fin keys → SkeletonKey) (a : Address keys) : SkeletonKey :=
  (a.2.map dictionary).getD .private_

/-- Read the first endpoint with the requested finite address, using the
same priority order as the paper decoder. -/
def endClassOnIds (ends : Fin count → GaugeEndpoint classes keys) (label : ℤ × ℤ)
    (key : Fin keys) (high : Bool) : Option (Fin classes) :=
  ((List.finRange count).find? (fun i =>
    decide ((ends i).label = label ∧ (ends i).key = key ∧ (ends i).high = high))).map
      (fun i => (ends i).owner)

theorem endClassOnIds_eq (a : TreeGauge.Codes classes keys) (ends : Fin count → GaugeEndpoint classes keys)
    (dictionary : Fin keys → SkeletonKey) (unique : Function.Injective dictionary)
    (label : ℤ × ℤ) (key : Fin keys) (high : Bool) :
    endClassOnIds ends label key high = (decodeGauge a dictionary ends).endClass label (dictionary key) high := by
  classical
  change ((List.finRange count).find? (fun i =>
    decide ((ends i).label = label ∧ (ends i).key = key ∧ (ends i).high = high))).map (fun i => (ends i).owner) =
    ((List.finRange count).find? (fun i => decide ((ends i).address dictionary = (label,dictionary key,high)))).map
      (fun i => (ends i).owner)
  congr 2
  funext i
  congr 1
  simp only [GaugeEndpoint.address, Prod.mk.injEq, unique.eq_iff]

def ownerCode (a : TreeGauge.Codes classes keys) (ends : Fin count → GaugeEndpoint classes keys)
    (address : Fin rows → Address keys) (active radial : Fin rows → Bool) (upper : Bool)
    (r : Fin rows) (c : Fin classes) : ℤ :=
  if active r = true ∧ (address r).1 = a.labels c then
    match (address r).2 with
    | none => 0
    | some key =>
      if endClassOnIds ends (address r).1 key (upper && !(radial r)) = some c then 1 else 0
  else 0

theorem intMatrix_read (f : Fin rows → Fin cols → ℤ) (w : Tensor (CVec total)) :
    Program.read (Packed.intMatrix f) w = fun u : Coord [rows,cols] => f (u 0) (u 1) := by
  funext o
  change (intSum rows (fun a => intSum cols (fun b =>
    .mul (.mul (.delta (.sub (.var (.outputAxis 0)) (.integer a.val)))
      (.delta (.sub (.var (.outputAxis 1)) (.integer b.val)))) (.integer (f a b))))).eval
      (lookup o .nil .nil) = f (o 0) (o 1)
  rw [eval_intSum]
  simp_rw [eval_intSum]
  let r : Fin rows := o 0
  let c : Fin cols := o 1
  change (∑ a : Fin rows, ∑ b : Fin cols,
    (if (r.val : ℤ)-a.val=0 then 1 else 0) *
    (if (c.val : ℤ)-b.val=0 then 1 else 0) * f a b) = f r c
  simp [sub_eq_zero, Fin.ext_iff.symm, ite_mul, mul_ite]

/-- The signed-tree layout supplies the integer endpoint labels. Numeric
pressure values continue to come from the parent's side basis tables. -/
def ownerMap (tree : Values P (CVec total)) (a : TreeGauge.Codes classes keys)
    (ends : Fin count → GaugeEndpoint classes keys) (address : Fin rows → Address keys)
    (active radial : Fin rows → Bool) (upper : Bool) : Values P (Owners rows classes) :=
  tree.pipeMaps (Packed.intMatrix (ownerCode a ends address active radial upper))

private theorem ownerMap_at (tree : Values P (CVec total)) (w : Tensor P)
    (a : TreeGauge.Codes classes keys) (ends : Fin count → GaugeEndpoint classes keys)
    (address : Fin rows → Address keys) (active radial : Fin rows → Bool) (upper : Bool)
    (r : Fin rows) (c : Fin classes) :
    Program.read (ownerMap tree a ends address active radial upper) w (pairCoord r c) =
      ownerCode a ends address active radial upper r c := by
  unfold Program.read ownerMap
  rw [TensorMap.pipeMaps_eval, readTuple tree w]
  exact congrFun (intMatrix_read _ _) (pairCoord r c)

def nativeDirection (p : PressureInputs P rows terms) (tree : Values P (CVec total))
    (a : TreeGauge.Codes classes keys) (ends : Fin count → GaugeEndpoint classes keys)
    (address : Fin rows → Address keys) (active radial : Fin rows → Bool) :
    Values P (Mat rows classes) :=
  p.direction (ownerMap tree a ends address active radial true)
    (ownerMap tree a ends address active radial false)

set_option maxHeartbeats 450000 in
theorem nativeDirection_at (p : PressureInputs P rows terms) (tree : Values P (CVec total))
    (w : Tensor P) (a : TreeGauge.Codes classes keys) (ends : Fin count → GaugeEndpoint classes keys)
    (dictionary : Fin keys → SkeletonKey) (unique : Function.Injective dictionary)
    (address : Fin rows → Address keys) (active radial : Fin rows → Bool)
    (fits : p.Matches w (fun r => PressureFace.ofKey (addressKey dictionary (address r))))
    (active_eq : ∀ r, active r = pressureZero (addressKey dictionary (address r)))
    (radial_eq : ∀ r, radial r = (PressureFace.ofKey (addressKey dictionary (address r))).radial)
    (r : Fin rows) (c : Fin classes) :
    Program.read (nativeDirection p tree a ends address active radial) w (pairCoord r c) =
      (decodeGauge a dictionary ends).dirReal c (address r).1 (addressKey dictionary (address r)) := by
  let G := decodeGauge a dictionary ends
  let f := PressureFace.ofKey (addressKey dictionary (address r))
  unfold nativeDirection
  rw [PressureInputs.direction_at p w _ fits, ownerMap_at, ownerMap_at]
  change (ownerCode a ends address active radial true r c : ℝ)*f.top -
    (ownerCode a ends address active radial false r c : ℝ)*f.bottom =
      G.dirReal c (address r).1 (addressKey dictionary (address r))
  by_cases h : pressureZero (addressKey dictionary (address r)) = true
  · have key : f.key = addressKey dictionary (address r) := PressureFace.ofKey_key _ h
    have hc : active r = true := (active_eq r).trans h
    have hr : radial r = f.radial := radial_eq r
    have dir := f.direction_eq G (address r).1 c
    rw [key] at dir
    rw [dir]
    unfold PressureFace.direction
    rw [key]
    by_cases label : (address r).1 = a.labels c
    · cases hk : (address r).2 with
      | none => simp [addressKey, hk, pressureZero] at h
      | some j =>
        have kj : addressKey dictionary (address r) = dictionary j := by simp [addressKey, hk]
        simp [ownerCode, hc, label, hk, kj, hr, endClassOnIds_eq a ends dictionary unique,
          G, decodeGauge, GaugeKey.GaugeKeyValues.endWeight]
    · simp [ownerCode, label, G, decodeGauge]
  · have hc : active r ≠ true := fun hn => h ((active_eq r).symm.trans hn)
    have dir : G.dirReal c (address r).1 (addressKey dictionary (address r)) = 0 := by
      simpa only [GaugeKey.GaugeKeyValues.dir, Complex.ofReal_re, Complex.zero_re] using
        congrArg Complex.re (dir_zero G _ _ c h)
    rw [dir]
    simp [ownerCode, hc]

theorem nativeWeight_at (p : PressureInputs P rows terms) (w : Tensor P)
    (key : Fin rows → SkeletonKey) (fits : p.Matches w (PressureFace.ofKey ∘ key))
    (r : Fin rows) (active : pressureZero (key r) = true) :
    Program.read p.top w (vecCoord r) = GaugeKey.GaugeKeyValues.keyWeight (key r) := by
  rw [p.top_at w _ fits, ← PressureFace.weight_eq, Function.comp_apply, PressureFace.ofKey_key _ active]

theorem nativeUnit_at (p : PressureInputs P rows terms) (w : Tensor P)
    (key : Fin rows → SkeletonKey) (fits : p.Matches w (PressureFace.ofKey ∘ key))
    (r : Fin rows) (active : pressureZero (key r) = true) :
    Program.read p.unit w (vecCoord r) = GaugeKey.unitMoment (key r) := by
  rw [p.unit_at w _ fits, ← PressureFace.unit_eq, Function.comp_apply, PressureFace.ofKey_key _ active]

end
end AlpogeBuckmaster.Translation.TreeGaugePhysical
