import Certificate.PressureShape
import Translation.HalfJoins
import Auxiliary.ShiftMesh

namespace AlpogeBuckmaster.Translation.PressureShape
open NumericalCertificates RealNode Splines PlaneJoins MvPolynomial
open Breakdown.CertCell.GivenShape
open Breakdown.CellCert.GivenFields (cellCount atFirst atSecond tDeriv xDeriv)
open ShiftEnclosure (packedEntry readAt_eval)
open private tTrace_eq xTrace_eq from Translation.HalfJoins
noncomputable section

def radialKnots (f : FieldLayout) (offset : ℕ) (w : Tensor (Vec n)) : Tensor (Vec (f.nt+1)) :=
  (ShiftEnclosure.slice (.here : Slot [Vec n] _) offset).eval (.cons w .nil)

def normalizedHeight (f : FieldLayout) (offset : ℕ) (w : Tensor (Vec n)) : Tensor (Vec (f.nx+1)) :=
  (ShiftEnclosure.slice (.here : Slot [Vec n] _) (offset+(f.nt+1))).eval (.cons w .nil)

def heightKnots (f : FieldLayout) (offset : ℕ) (w : Tensor (Vec n)) : Tensor (Vec (f.nx+1)) :=
  (height f offset (.here : Slot [Vec n] _)).eval (.cons w .nil)

def coefficients (f : FieldLayout) (offset : ℕ) (k : Fin f.count) (w : Tensor (Vec n)) :
    Tensor (FieldCoeffs f) :=
  (readCoefficients f offset k (.here : Slot [Vec n] _)).eval (.cons w .nil)

theorem coefficients_entry (f : FieldLayout) (offset : ℕ) (k : Fin f.count) (w : Tensor (Vec n))
    (i : Fin f.nt) (j : Fin f.nx) (p : Fin (f.dt+1)) (q : Fin (f.dx+1)) :
    coefficients f offset k w (coeffCoord i j p q) =
      ⟨vectorEntry w (address f offset k i j p q 0),vectorEntry w (address f offset k i j p q 1)⟩ := by
  let index : ℤ := (coefficientBase f offset k : ℤ) +
    2*(((i.val*f.nx+j.val)*(f.dt+1)+p.val)*(f.dx+1)+q.val)
  let select (l : Coord [n]) (j : ℤ) : ℝ := ((if ((l 0).val : ℤ)-j=0 then 1 else 0 : ℤ) : ℝ)
  change (∑ l : Coord [n], (⟨select l index * w l,select l (index+1) * w l⟩ : ℂ)) = _
  have realIndex : index = (address f offset k i j p q 0 : ℤ) := by
    simp only [index,address,Nat.add_zero]
    push_cast
    ring
  have imagIndex : index+1 = (address f offset k i j p q 1 : ℤ) := by
    simp only [index,address]
    push_cast
    ring
  apply Complex.ext
  · rw [Complex.re_sum]
    exact realIndex ▸ sum_delta_vector w (address f offset k i j p q 0)
  · rw [Complex.im_sum]
    exact imagIndex ▸ sum_delta_vector w (address f offset k i j p q 1)

private theorem slice_entry (w : Tensor (Vec n)) (offset m : ℕ) (j : Fin m) :
    ((ShiftEnclosure.slice (.here : Slot [Vec n] _) offset).eval (.cons w .nil)) (vecCoord j) =
      vectorEntry w (offset+j.val) := by
  change (∑ a : Coord [n],
    ((if ((a 0).val : ℤ)-((offset : ℤ)+j.val)=0 then 1 else 0 : ℤ) : ℝ)*w a) = _
  rw [← Nat.cast_add]
  exact sum_delta_vector w (offset+j.val)

theorem height_entry (f : FieldLayout) (offset : ℕ) (w : Tensor (Vec n))
    (fit : offset+f.width ≤ n) (j : Fin (f.nx+1)) :
    heightKnots f offset w (vecCoord j) = 2 * normalizedHeight f offset w (vecCoord j) - 1 := by
  let ix := offset+(f.nt+1)+j.val
  have bound : ix < n := by unfold ix FieldLayout.width at *; omega
  have all : vectorEntry (fun a : Coord [n] => 2*w a-1) ix =
      2*vectorEntry w ix-1 := by simp only [vectorEntry,dite_eq_left bound]
  change (∑ a : Coord [n], ((if ((a 0).val : ℤ)-((offset+(f.nt+1) : ℕ)+ (j.val : ℤ))=0
    then 1 else 0 : ℤ) : ℝ)*(2*w a-1)) = _
  rw [← Nat.cast_add, show offset+(f.nt+1)+j.val = ix from rfl, sum_delta_vector, all]
  rw [normalizedHeight, slice_entry]

attribute [local irreducible] Region.Mem

private theorem fold_pass (w : Tensor (Vec n)) (test : Tuple Tensor [R0])
    (rs : List (Region (Vec n) [R0])) (r : Region (Vec n) [R0])
    (mem : r ∈ rs) (pass : (rs.foldr Region.inter empty).Mem w test) : r.Mem w test := by
  induction rs with
  | nil => simp at mem
  | cons a rs ih =>
    have parts := (Region.inter_mem a (rs.foldr Region.inter empty) w test).mp pass
    rcases List.mem_cons.mp mem with e | e
    · exact e ▸ parts.1
    · exact ih e parts.2

theorem field_pass (s : Layout k) (w : (certificate s).witness)
    (i : Fin (k+1)) (r : Region (Data s) [R0])
    (mem : r ∈ fieldChecks (s.field i) (s.offset i) (Data s).shape.head!)
    (ε : ℝ) (he : 0 < ε) : r.Mem w.val (.cons (fun _ => ε) .nil) := by
  let test : Tuple Tensor [R0] := .cons (fun _ => ε) .nil
  have h : (certificate s).premise.Mem w.val test := by
    unfold Region.Mem
    exact ⟨fun _ => he,trivial⟩
  exact fold_pass w.val test (checks s) r (List.mem_flatMap.mpr ⟨i,List.mem_finRange i,mem⟩)
    (w.property test h)

theorem equality_of_check (a b : ℕ) (sign shift : ℤ) (w : Tensor (Vec n))
    (pass : ∀ ε : ℝ, 0 < ε → (equalityCheck a b sign shift).Mem w (.cons (fun _ => ε) .nil)) :
    vectorEntry w a = (sign : ℝ)*vectorEntry w b + shift := by
  by_contra h
  let e := vectorEntry w a - (sign : ℝ)*vectorEntry w b - shift
  have hn : e ≠ 0 := by intro hz; apply h; dsimp [e] at hz; linarith
  have z := pass |e| (abs_pos.mpr hn)
  unfold Region.Mem at z
  let env : Tuple Tensor [Vec n,R0] := .cons w (.cons (fun _ => |e|) .nil)
  let x := (ShiftEnclosure.readAt (.here : Slot [Vec n,R0] _) a).eval env
  let y := (ShiftEnclosure.readAt (.here : Slot [Vec n,R0] _) b).eval env
  have hx (o : Coord []) : x o = vectorEntry w a := by
    have h := readAt_eval (.here : Slot [Vec n,R0] _) a env o
    change x o = packedEntry w 0 a at h
    simpa only [packedEntry,Nat.zero_add,vectorEntry] using h
  have hy (o : Coord []) : y o = vectorEntry w b := by
    have h := readAt_eval (.here : Slot [Vec n,R0] _) b env o
    change y o = packedEntry w 0 b at h
    simpa only [packedEntry,Nat.zero_add,vectorEntry] using h
  have pos := z.1 (fun j => Fin.elim0 j)
  change 0 < ∑ r : Coord [], ∑ t : Coord [], ∑ _ : Coord [],
    (|e| - Real.sqrt ((x r-(sign : ℝ)*y t-shift)^2)) at pos
  simp only [hx,hy,Real.sqrt_sq_eq_abs] at pos
  change 0 < ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [], (|e|-|e|) at pos
  simp at pos

theorem field_fits (s : Layout k) (i : Fin (k+1)) :
    s.offset i + (s.field i).width ≤ (Data s).shape.head! := by
  let sizes := List.ofFn (fun j => (s.field j).width)
  have h : i.val < sizes.length := by simpa only [sizes,List.length_ofFn] using i.isLt
  have split := congrArg List.sum (List.take_append_drop i.val sizes)
  rw [List.sum_append,List.drop_eq_getElem_cons h,List.sum_cons] at split
  have width : sizes[i.val] = (s.field i).width := List.getElem_ofFn h
  rw [width] at split
  change (sizes.take i.val).sum + (s.field i).width ≤ sizes.sum
  omega

private theorem mesh_of_knots (t : Tensor (Vec (nt+1))) (x z : Tensor (Vec (nx+1)))
    (tPass : MeshPass t) (zPass : MeshPass z)
    (entries : ∀ j : Fin (nx+1), x (vecCoord j) = 2*z (vecCoord j)-1)
    (opposite : ∀ j : Fin (nx+1), -x (vecCoord j.rev) = x (vecCoord j)) :
    IsFullMesh ⟨List.ofFn (t ∘ vecCoord),List.ofFn (x ∘ vecCoord)⟩ ∧
      ((List.ofFn (x ∘ vecCoord)).map Neg.neg).reverse = List.ofFn (x ∘ vecCoord) := by
  obtain ⟨rt,lt,ut⟩ := meshAxis_list t tPass
  obtain ⟨mono,lo,hi⟩ := meshAxis_geometry z zPass
  have first : x (vecCoord 0) = -1 := by
    change z (vecCoord 0) = 0 at lo
    rw [entries,lo]
    norm_num
  have last : x (vecCoord (Fin.last nx)) = 1 := by
    change z (vecCoord (Fin.last nx)) = 1 at hi
    rw [entries,hi]
    norm_num
  refine ⟨⟨rt,?_,lt,ut,?_,?_⟩,?_⟩
  · apply List.pairwise_ofFn.mpr
    intro a b hab
    change x (vecCoord a) < x (vecCoord b)
    have h : z (vecCoord a) < z (vecCoord b) := mono hab
    rw [entries,entries]
    linarith
  · change (List.ofFn _).head? = _
    rw [List.ofFn_succ]
    exact congrArg some first
  · change (List.ofFn _).getLast? = _
    rw [List.ofFn_succ_last,List.getLast?_append,List.getLast?_singleton,Option.some_or]
    change some (x (vecCoord (Fin.last nx))) = _
    exact congrArg some last
  · apply List.ext_getElem
    · simp
    · intro j ha hb
      let J : Fin (nx+1) := ⟨j,by simpa only [List.length_ofFn] using hb⟩
      simp only [List.getElem_reverse,List.getElem_map,List.getElem_ofFn,List.length_map,List.length_ofFn,
        Nat.add_sub_cancel,Function.comp_apply]
      have rev : J.rev = ⟨nx-j,by omega⟩ := Fin.ext (by simp [J,Fin.val_rev])
      simpa only [rev] using opposite J

theorem mesh_model (s : Layout k) (w : (certificate s).witness) (i : Fin (k+1)) :
    let f := s.field i
    let offset := s.offset i
    let t := radialKnots f offset w.val
    let x := heightKnots f offset w.val
    let tBreaks := List.ofFn (t ∘ vecCoord)
    let xBreaks := List.ofFn (x ∘ vecCoord)
    IsFullMesh ⟨tBreaks,xBreaks⟩ ∧ (xBreaks.map Neg.neg).reverse = xBreaks := by
  intro f offset t x tBreaks xBreaks
  let z := normalizedHeight f offset w.val
  have pass (ε : ℝ) (he : 0 < ε) := (Region.inter_mem _ _ _ _).mp
    (field_pass s w i (meshChecks f offset _) (List.mem_cons_self ..) ε he)
  have tPass : MeshPass t := by
    intro ε he
    have h := (pass ε he).1
    unfold JoinedScalar.axisCheck Region.Mem at h
    rw [TensorMap.pipeMaps_eval] at h
    exact h
  have zPass : MeshPass z := by
    intro ε he
    have h := (pass ε he).2
    unfold JoinedScalar.axisCheck Region.Mem at h
    rw [TensorMap.pipeMaps_eval] at h
    exact h
  have entries (j : Fin (f.nx+1)) : x (vecCoord j) = 2*z (vecCoord j)-1 :=
    height_entry _ _ _ (field_fits s i) j
  have opposite (j : Fin (f.nx+1)) : -x (vecCoord j.rev) = x (vecCoord j) := by
    let a := offset+(f.nt+1)+j.val
    let b := offset+(f.nt+1)+j.rev.val
    have mem : equalityCheck a b (-1) 1 ∈ fieldChecks f offset (Data s).shape.head! :=
      List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr ⟨j,List.mem_finRange j,rfl⟩))
    have eq := equality_of_check a b (-1) 1 w.val (fun ε he => field_pass s w i _ mem ε he)
    rw [entries,entries]
    dsimp only [z,normalizedHeight]
    rw [slice_entry,slice_entry]
    change vectorEntry w.val a = -1 * vectorEntry w.val b + 1 at eq
    change -(2*vectorEntry w.val b-1) = 2*vectorEntry w.val a-1
    linarith
  exact mesh_of_knots t x z tPass zPass entries opposite

theorem joined_spline (t : Tensor (Vec (nt+1))) (x : Tensor (Vec (nx+1)))
    (c : Tensor (Coeffs nt nx dt dx))
    (mesh : IsFullMesh (decodeHalf t x c).mesh) (pass : HalfPass t x c 0) :
    IsJoinedSpline 0 0 (decodeHalf t x c) := by
  have countT : cellCount (decodeHalf t x c).mesh.tBreaks = nt := cellCount_ofFn t
  have countX : cellCount (decodeHalf t x c).mesh.xBreaks = nx := cellCount_ofFn x
  refine ⟨mesh, ?_, ?_⟩
  · intro i hi hi' j hj o ho
    rw [countT] at hi'
    let I : Fin (nt-1) := ⟨i-1, by omega⟩
    let J : Fin nx := ⟨j, countX ▸ hj⟩
    have hir : (rightCell I).val = i := by change i-1+1=i; omega
    have knot : (decodeHalf t x c).mesh.tBreaks.getD i 0 = t (vecCoord (joinKnot I)) := by
      rw [← hir]
      exact knot_getD t (joinKnot I) 0
    rw [knot, ← hir]
    change atFirst _ (tDeriv o ((decodeHalf t x c).piece (leftCell I).val J.val)) =
      atFirst _ (tDeriv o ((decodeHalf t x c).piece (rightCell I).val J.val))
    rw [piece_tTrace,piece_tTrace]
    exact Finset.sum_congr rfl fun q _ => by rw [tTrace_eq t x c pass I J q o ho]
  · intro j hj hj' i hi o ho
    rw [countX] at hj'
    let J : Fin (nx-1) := ⟨j-1, by omega⟩
    let I : Fin nt := ⟨i, countT ▸ hi⟩
    have hjr : (rightCell J).val = j := by change j-1+1=j; omega
    have knot : (decodeHalf t x c).mesh.xBreaks.getD j 0 = x (vecCoord (joinKnot J)) := by
      rw [← hjr]
      exact knot_getD x (joinKnot J) 0
    rw [knot, ← hjr]
    change atSecond _ (xDeriv o ((decodeHalf t x c).piece I.val (leftCell J).val)) =
      atSecond _ (xDeriv o ((decodeHalf t x c).piece I.val (rightCell J).val))
    rw [piece_xTrace,piece_xTrace]
    exact Finset.sum_congr rfl fun p _ => by rw [xTrace_eq t x c pass I J p o ho]

theorem joins_pass (s : Layout k) (w : (certificate s).witness)
    (i : Fin (k+1)) (j : Fin (s.field i).count) :
    let f := s.field i
    let offset := s.offset i
    HalfPass (radialKnots f offset w.val) (heightKnots f offset w.val)
      (coefficients f offset j w.val) 0 := by
  intro f offset ε he o ho
  obtain rfl : o = 0 := by omega
  have mem : joinCheck f offset _ j ∈ fieldChecks f offset (Data s).shape.head! :=
    List.mem_cons_of_mem _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨j,List.mem_finRange j,List.mem_cons_self ..⟩))
  have h := field_pass s w i (joinCheck f offset _ j) mem ε he
  unfold joinCheck JoinedScalar.interiorCheck Region.Mem at h
  simp only [TensorMap.pipeMaps_eval] at h
  exact ⟨h.1,h.2.1⟩

end
end AlpogeBuckmaster.Translation.PressureShape
