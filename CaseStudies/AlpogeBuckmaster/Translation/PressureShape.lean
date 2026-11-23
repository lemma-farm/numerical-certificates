import Translation.PressureShapeTables
import Translation.PressureKey

namespace AlpogeBuckmaster.Translation.PressureShape
open NumericalCertificates RealNode Splines PlaneJoins MvPolynomial
open Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape Breakdown.CellReduction.Instantiation
open Breakdown.CellCert.GivenFields (Spline cellCount atFirst tDeriv)
noncomputable section

private theorem neg_key (f : FieldLayout) (j : Fin f.count) :
    (f.key (f.neg j)).paperKey = (f.key j).paperKey.negKey :=
  congrArg (fun z : ℤ × ℤ × ℤ => (⟨(z.1,z.2.1),z.2.2⟩ : FieldKey)) (f.neg_tag j)

private theorem flip_key (f : FieldLayout) (j : Fin f.count) :
    (f.key (f.flip j)).paperKey = (f.key j).paperKey.flipKey :=
  congrArg (fun z : ℤ × ℤ × ℤ => (⟨(z.1,z.2.1),z.2.2⟩ : FieldKey)) (f.flip_tag j)

private theorem injective_key (f : FieldLayout) :
    Function.Injective (fun j => (f.key j).paperKey) := fun _ _ h =>
  f.key_injective (congrArg (fun q : FieldKey => (q.label.1,q.label.2,q.phaseIndex)) h)

def keySet (f : FieldLayout) : Finset FieldKey := Finset.univ.image (fun j => (f.key j).paperKey)

private theorem mem_keys (f : FieldLayout) (k : FieldKey) :
    k ∈ keySet f ↔ ∃ j, (f.key j).paperKey = k := by
  simp [keySet]

def splineAt (f : FieldLayout) (off : ℕ) (w : Tensor (Vec n)) (k : Fin f.count) : Spline :=
  decodeHalf (radialKnots f off w) (heightKnots f off w) (coefficients f off k w)

def amplitudeAt (f : FieldLayout) (off : ℕ) (w : Tensor (Vec n)) (k : Fin f.count) : PressureKeyAmp :=
  ⟨splineAt f off w k,(f.key k).lowOrder,(f.key k).highOrder,(f.key k).axisOrder⟩

def fieldData (f : FieldLayout) (off : ℕ) (w : Tensor (Vec n)) : PressureFieldData where
  keys := keySet f
  amp k := if h : ∃ j, (f.key j).paperKey = k then amplitudeAt f off w (Classical.choose h)
    else ⟨⟨⟨[],[]⟩,fun _ _ => 0⟩,0,0,0⟩

theorem fieldData_amplitude (f : FieldLayout) (off : ℕ) (w : Tensor (Vec n)) (k : Fin f.count) :
    (fieldData f off w).amp (f.key k).paperKey = amplitudeAt f off w k := by
  have found : ∃ j, (f.key j).paperKey = (f.key k).paperKey := ⟨k,rfl⟩
  simp only [fieldData, dite_eq_left found]
  rw [injective_key f (Classical.choose_spec found)]

private theorem key_check (s : Layout k) (w : (certificate s).witness)
    (i : Fin (k+1)) (j : Fin (s.field i).count) (r : Region (Data s) [R0])
    (mem : r ∈ coefficientChecks (s.field i) (s.offset i) _ j ++ traceCheck (s.field i) (s.offset i) _ j)
    (ε : ℝ) (he : 0 < ε) : r.Mem w.val (.cons (fun _ => ε) .nil) := by
  apply field_pass s w i r _ ε he
  apply List.mem_cons_of_mem
  apply List.mem_append_right
  exact List.mem_flatMap.mpr ⟨j, List.mem_finRange j, List.mem_cons_of_mem _ mem⟩

private theorem coeff_checks (f : FieldLayout) (off n : ℕ) (key : Fin f.count)
    (i : Fin f.nt) (j : Fin f.nx) (p : Fin (f.dt+1)) (q : Fin (f.dx+1)) (ri : Fin 2) :
    equalityCheck (n := n) (address f off (f.neg key) i j p q ri) (address f off key i j p q ri)
      ((-1 : ℤ)^ri.val) 0 ∈ coefficientChecks f off n key ∧
    equalityCheck (n := n) (address f off (f.flip key) i j p q ri) (address f off key i j.rev p q ri)
      ((-1 : ℤ)^q.val) 0 ∈ coefficientChecks f off n key := by
  constructor <;>
    exact List.mem_flatMap.mpr ⟨i,List.mem_finRange i,List.mem_flatMap.mpr ⟨j,List.mem_finRange j,
      List.mem_flatMap.mpr ⟨p,List.mem_finRange p,List.mem_flatMap.mpr ⟨q,List.mem_finRange q,
        List.mem_flatMap.mpr ⟨ri,List.mem_finRange ri,by simp⟩⟩⟩⟩⟩

private theorem coeff_neg (s : Layout k) (w : (certificate s).witness)
    (l : Fin (k+1)) (key : Fin (s.field l).count)
    (i : Fin (s.field l).nt) (j : Fin (s.field l).nx)
    (p : Fin ((s.field l).dt+1)) (q : Fin ((s.field l).dx+1)) :
    let f := s.field l
    let off := s.offset l
    coefficients f off (f.neg key) w.val (coeffCoord i j p q) =
      starRingEnd ℂ (coefficients f off key w.val (coeffCoord i j p q)) := by
  intro f off
  have eq (ri : Fin 2) := equality_of_check (address f off (f.neg key) i j p q ri)
    (address f off key i j p q ri) ((-1 : ℤ)^ri.val) 0 w.val
    (fun ε he => key_check s w l key _ (List.mem_append_left _ (coeff_checks f off _ key i j p q ri).1) ε he)
  rw [coefficients_entry,coefficients_entry]
  apply Complex.ext
  · have h := eq 0
    simpa using h
  · have h := eq 1
    simpa using h

private theorem coeff_flip (s : Layout k) (w : (certificate s).witness)
    (l : Fin (k+1)) (key : Fin (s.field l).count)
    (i : Fin (s.field l).nt) (j : Fin (s.field l).nx)
    (p : Fin ((s.field l).dt+1)) (q : Fin ((s.field l).dx+1)) :
    let f := s.field l
    let off := s.offset l
    coefficients f off (f.flip key) w.val (coeffCoord i j p q) =
      (-1 : ℂ)^q.val * coefficients f off key w.val (coeffCoord i j.rev p q) := by
  intro f off
  have eq (ri : Fin 2) := equality_of_check (address f off (f.flip key) i j p q ri)
    (address f off key i j.rev p q ri) ((-1 : ℤ)^q.val) 0 w.val
    (fun ε he => key_check s w l key _ (List.mem_append_left _ (coeff_checks f off _ key i j p q ri).2) ε he)
  have cast : (((-1 : ℤ)^q.val : ℤ) : ℂ) = (-1 : ℂ)^q.val := by push_cast; rfl
  rw [coefficients_entry,coefficients_entry,← cast,← Complex.ofReal_intCast]
  apply Complex.ext
  · simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero]
    exact (eq 0).trans (add_zero _)
  · simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,add_zero]
    exact (eq 1).trans (add_zero _)

private theorem neg_spline (s : Layout k) (w : (certificate s).witness)
    (l : Fin (k+1)) (key : Fin (s.field l).count) :
    let f := s.field l
    let off := s.offset l
    SplineAgrees (splineAt f off w.val (f.neg key)) (splineAt f off w.val key).conj := by
  intro f off
  refine ⟨rfl, ?_⟩
  intro i hi j hj
  have hi' : i < f.nt := (cellCount_ofFn (radialKnots f off w.val)) ▸ hi
  have hj' : j < f.nx := (cellCount_ofFn (heightKnots f off w.val)) ▸ hj
  simp only [splineAt,decodeHalf,Spline.conj,hi',hj',↓reduceDIte,map_sum,map_mul,map_pow,map_C,map_X]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by
    rw [coeff_neg s w l key ⟨i,hi'⟩ ⟨j,hj'⟩ p q]

private theorem reflect_monomial (c : ℂ) (p q : ℕ) :
    reflectPoly (C c * X 0 ^ p * X 1 ^ q) =
      C ((-1 : ℂ)^q*c) * X 0 ^ p * X 1 ^ q := by
  have negX : -X (1 : Fin 2) = C (-1 : ℂ) * X 1 := by simp
  simp only [reflectPoly,map_mul,map_pow,bind₁_C_right,bind₁_X_right,ite_true,
    show (1 : Fin 2) ≠ 0 by decide,ite_false]
  rw [negX,mul_pow,← C_pow]
  ring

private theorem flip_spline (s : Layout k) (w : (certificate s).witness)
    (l : Fin (k+1)) (key : Fin (s.field l).count) :
    let f := s.field l
    let off := s.offset l
    SplineAgrees (splineAt f off w.val (f.flip key)) (reflectSpline false (splineAt f off w.val key)) := by
  intro f off
  refine ⟨?_, ?_⟩
  · have sym := (mesh_model s w l).2
    change (splineAt f off w.val (f.flip key)).mesh =
      ⟨(splineAt f off w.val key).mesh.tBreaks, ((splineAt f off w.val key).mesh.xBreaks.map Neg.neg).reverse⟩
    rw [show ((splineAt f off w.val key).mesh.xBreaks.map Neg.neg).reverse =
      (splineAt f off w.val key).mesh.xBreaks from sym]
    rfl
  · intro i hi j hj
    have hi' : i < f.nt := (cellCount_ofFn (radialKnots f off w.val)) ▸ hi
    have hj' : j < f.nx := (cellCount_ofFn (heightKnots f off w.val)) ▸ hj
    let J : Fin f.nx := ⟨j,hj'⟩
    have count : cellCount (splineAt f off w.val key).mesh.xBreaks = f.nx :=
      cellCount_ofFn (heightKnots f off w.val)
    have rev : f.nx-1-j = J.rev.val := by
      change f.nx-1-j = f.nx-(j+1)
      omega
    simp only [reflectSpline,count,rev,Bool.false_eq_true,ite_false,C_1,one_mul]
    simp only [splineAt,decodeHalf,hi',hj',J.rev.isLt,↓reduceDIte]
    unfold reflectPoly
    simp only [map_sum]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [coeff_flip s w l key ⟨i,hi'⟩ J p q]
    exact (reflect_monomial _ _ _).symm

private theorem coeff_origin (s : Layout k) (w : (certificate s).witness)
    (l : Fin (k+1)) (key : Fin (s.field l).count) (low : ((s.field l).key key).lowOrder = 0)
    (j : Fin (s.field l).nx) (q : Fin ((s.field l).dx+1)) :
    let f := s.field l
    let off := s.offset l
    let c := coefficients f off key w.val
    c (coeffCoord 0 j 0 q) =
      if (f.key key).azimuth = 0 ∧ q.val = 0 then c (coeffCoord 0 0 0 0) else 0 := by
  intro f off c
  have eq (ri : Fin 2) := equality_of_check (address f off key 0 j 0 q ri)
    (address f off key 0 0 0 0 ri) (if (f.key key).azimuth = 0 ∧ q.val = 0 then 1 else 0) 0 w.val
    (fun ε he => key_check s w l key _ (List.mem_append_right _ (by
      rw [traceCheck,ite_eq_left low]
      exact List.mem_flatMap.mpr ⟨j,List.mem_finRange j,List.mem_flatMap.mpr ⟨q,List.mem_finRange q,
        List.mem_map.mpr ⟨ri,List.mem_finRange ri,rfl⟩⟩⟩)) ε he)
  dsimp only [c]
  rw [coefficients_entry,coefficients_entry]
  by_cases h : (f.key key).azimuth = 0 ∧ q.val = 0
  · rw [ite_eq_left h]
    apply Complex.ext
    · have e := eq 0
      rw [ite_eq_left h] at e
      simpa using e
    · have e := eq 1
      rw [ite_eq_left h] at e
      simpa using e
  · rw [ite_eq_right h]
    apply Complex.ext
    · have e := eq 0
      rw [ite_eq_right h] at e
      simpa using e
    · have e := eq 1
      rw [ite_eq_right h] at e
      simpa using e

private theorem origin_spline (s : Layout k) (w : (certificate s).witness)
    (l : Fin (k+1)) (key : Fin (s.field l).count) (low : ((s.field l).key key).lowOrder = 0) :
    let f := s.field l
    let off := s.offset l
    let A := splineAt f off w.val key
    let c := coefficients f off key w.val (coeffCoord 0 0 0 0)
    ∀ j < cellCount A.mesh.xBreaks,
      atFirst 0 (A.piece 0 j) = C (if (f.key key).azimuth = 0 then c else 0) := by
  intro f off A c j hj
  let t := radialKnots f off w.val
  let x := heightKnots f off w.val
  let coefs := coefficients f off key w.val
  let J : Fin f.nx := ⟨j, (cellCount_ofFn x) ▸ hj⟩
  have trace (q : Fin (f.dx+1)) : tTrace coefs 0 J q 0 0 = coefs (coeffCoord 0 J 0 q) := by
    unfold tTrace
    rw [Finset.sum_eq_single (0 : Fin (f.dt+1))]
    · simp [jetValue]
    · intro p _ hp
      have pos : p.val ≠ 0 := fun h => hp (Fin.ext h)
      simp [jetValue,zero_pow pos]
    · simp
  have atZero := piece_tTrace t x coefs (0 : Fin f.nt) J 0 0
  change atFirst 0 (A.piece 0 j) = _
  rw [show atFirst 0 (A.piece 0 j) = _ from atZero]
  have coeffs0 (q : Fin (f.dx+1)) : tTrace coefs 0 J q 0 0 =
      if (f.key key).azimuth = 0 ∧ q.val = 0 then c else 0 :=
    (trace q).trans (coeff_origin s w l key low J q)
  simp_rw [coeffs0]
  rw [Finset.sum_eq_single (0 : Fin (f.dx+1))]
  · simp [c]
  · intro q _ h
    have notZero : q.val ≠ 0 := fun e => h (Fin.ext e)
    simp [notZero]
  · simp

private theorem neg_mem (f : FieldLayout) (q : FieldKey) (h : q ∈ keySet f) :
    q.negKey ∈ keySet f := by
  obtain ⟨j,rfl⟩ := (mem_keys f q).mp h
  exact (mem_keys f _).mpr ⟨f.neg j,neg_key f j⟩

private theorem flip_mem (f : FieldLayout) (q : FieldKey) (h : q ∈ keySet f) :
    q.flipKey ∈ keySet f := by
  obtain ⟨j,rfl⟩ := (mem_keys f q).mp h
  exact (mem_keys f _).mpr ⟨f.flip j,flip_key f j⟩

private theorem neg_involutive (q : FieldKey) : q.negKey.negKey = q := by
  rcases q with ⟨⟨a,b⟩,j⟩
  simp [FieldKey.negKey]

private theorem flip_involutive (q : FieldKey) : q.flipKey.flipKey = q := by
  rcases q with ⟨⟨a,b⟩,j⟩
  simp [FieldKey.flipKey,labelFlip]

/-- The certificate's decoded keys and amplitudes satisfy every pressure field
condition in the paper. -/
theorem isPressureFieldData_of_witness (s : Layout k) (w : (certificate s).witness)
    (i : Fin (k+1)) : IsPressureFieldData (fieldData (s.field i) (s.offset i) w.val) := by
  let f := s.field i
  let off := s.offset i
  let D := fieldData f off w.val
  have key (q : FieldKey) (hq : q ∈ D.keys) : ∃ j, (f.key j).paperKey = q := (mem_keys f q).mp hq
  have amp (j : Fin f.count) := fieldData_amplitude f off w.val j
  refine {
    keys_neg := fun q => ⟨neg_mem f q, fun h => neg_involutive q ▸ neg_mem f q.negKey h⟩
    keys_flip := fun q => ⟨flip_mem f q, fun h => flip_involutive q ▸ flip_mem f q.flipKey h⟩
    neg_amp := ?_, flip_amp := ?_, neg_orders := ?_, flip_orders := ?_, amp_class := ?_,
    highOrder_ge := ?_, typeOne_axis := ?_, typeOne_origin := ?_, typeTwo_axis := ?_, typeTwo_origin := ?_ }
  · intro q h
    obtain ⟨j,rfl⟩ := key q h
    rw [← neg_key f j,amp,amp]
    exact neg_spline s w i j
  · intro q h
    obtain ⟨j,rfl⟩ := key q h
    rw [← flip_key f j,amp,amp]
    exact flip_spline s w i j
  · intro q h
    obtain ⟨j,rfl⟩ := key q h
    rw [← neg_key f j,amp,amp]
    exact ⟨congrArg Prod.fst (f.neg_orders j),congrArg (fun a => a.2.1) (f.neg_orders j),
      congrArg (fun a => a.2.2) (f.neg_orders j)⟩
  · intro q h
    obtain ⟨j,rfl⟩ := key q h
    rw [← flip_key f j,amp,amp]
    exact ⟨congrArg Prod.fst (f.flip_orders j),congrArg (fun a => a.2.1) (f.flip_orders j),
      congrArg (fun a => a.2.2) (f.flip_orders j)⟩
  · intro q h
    obtain ⟨j,rfl⟩ := key q h
    rw [amp]
    exact joined_spline _ _ _ (mesh_model s w i).1 (joins_pass s w i j)
  · intro q h
    obtain ⟨j,rfl⟩ := key q h
    rw [amp]
    exact f.high j
  · intro q h hn
    obtain ⟨j,rfl⟩ := key q h
    rw [amp]
    exact f.axis_nonzero j hn
  · intro q h hn
    obtain ⟨j,rfl⟩ := key q h
    rw [amp]
    rcases Nat.eq_zero_or_pos (f.key j).lowOrder with low | low
    · right
      intro x hx
      have hn' : ((s.field i).key j).azimuth ≠ 0 := hn
      have eq := origin_spline s w i j low x hx
      dsimp only at eq
      rw [ite_eq_right hn',C_0] at eq
      exact eq
    · exact Or.inl low
  · intro q h h0
    obtain ⟨j,rfl⟩ := key q h
    rw [amp]
    exact f.axis_zero j h0
  · intro q h h0 low
    obtain ⟨j,rfl⟩ := key q h
    rw [amp] at low ⊢
    refine ⟨coefficients f off j w.val (coeffCoord 0 0 0 0), ?_⟩
    intro x hx
    have h0' : ((s.field i).key j).azimuth = 0 := h0
    have eq := origin_spline s w i j low x hx
    dsimp only at eq
    rw [ite_eq_left h0'] at eq
    exact eq

def decode (s : Layout k) (w : Tensor (Data s)) : PressureShapeEntry k where
  centre := fieldData (s.field 0) (s.offset 0) w
  tangent i := fieldData (s.field i.succ) (s.offset i.succ) w

/-- Install the gradient of the decoded pressure with the paper's kinetic
correction. This uses the supplied profile and the ambient velocity map. -/
def withPressureData {C : Type} (s : Layout k) (w : Tensor (Data s))
    (D : CellLayerData k C nE nM) (R : ProfileShapeEntry k) : CellLayerData k C nE nM :=
  let g (q : Fin k → ℝ) (σ : ℝ) (y : Space) :=
    gradient (fun y' => (decode s w).pressure R q σ y' - ‖D.cert.profile q σ y'‖^2 / 2) y
  {D with cert := {D.cert with pressureGrad := g}}

theorem isPressureShapeEntry_of_witness {C : Type} (s : Layout k) (w : (certificate s).witness)
    (D : CellLayerData k C nE nM) (R : ProfileShapeEntry k) :
    IsPressureShapeEntry (withPressureData s w.val D R) R (decode s w.val) where
  centre_valid := isPressureFieldData_of_witness s w 0
  tangent_valid i := isPressureFieldData_of_witness s w i.succ
  pressureGrad_eq _ _ _ := rfl

end
end AlpogeBuckmaster.Translation.PressureShape
