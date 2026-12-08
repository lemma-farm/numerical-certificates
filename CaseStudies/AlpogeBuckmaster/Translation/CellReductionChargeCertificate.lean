import Certificate.EntryChargeTableChecks
import Translation.CellReductionRegularity
import Translation.CellLeafScalarProgram

namespace AlpogeBuckmaster.Translation.CellCalculusRecord
open NumericalCertificates RealNode Breakdown.CertCell CellCalculus MeasureTheory
open EntryChargeData (boundRegion modeRegion)
open CellBoxReplay (scalarValue)
open private member_of_fold from Auxiliary.CellMesh
open private resolvedRow from Translation.EntryChargeData
open private cornerScalar boundInputs modeInputs appendSlack from Certificate.EntryChargeTableChecks
open private readScalar_eval from Translation.CellLeafScalarProgram
open private withInputs inputRefs liftRefs withBound from NumericalCertificates.DSL
noncomputable section

variable {P : TensorTy} {s : RowShift.Layout n} {k : ℕ}

private theorem cornerScalar_eval (a : Slot Γ (EntryChargeData.CornerTable classes))
    (row : Fin classes) (field : Fin 7) (corner : Fin 4) (env : Tuple Tensor Γ) :
    (cornerScalar a row field corner).eval env =
      fun _ => env.get a (SignedTree.formCoord row field corner) := by
  funext o
  change (∑ u : Coord [classes,7,4], gate (u 0) row * gate (u 1) field * gate (u 2) corner *
    env.get a u) = _
  rw [SignedTree.sumForms]
  change (∑ i : Fin classes, ∑ j : Fin 7, ∑ h : Fin 4, gate i row * gate j field * gate h corner *
    env.get a (SignedTree.formCoord i j h)) = _
  simp [gate_eq, ite_mul]

private def FiniteLayout.boundAt (l : FiniteLayout P s k) (K : Fin n) (row : Fin (l.chargeRows+1))
    (field : Fin 7) (corner : Fin 4) : Region P [R0] :=
  boundRegion (l.chargeCorners K) (l.chargeStretch K) (l.chargeCap K)
    (resolvedRow l.chargeKey (s.mesh.cells K).resolved row) row field corner

private def FiniteLayout.modeAt (l : FiniteLayout P s k) (K : Fin n) (row : Fin (l.chargeRows+1))
    (corner : Fin 4) : Region P [R0] :=
  modeRegion (l.chargeCorners K) row corner

private def FiniteLayout.chargeRegions (l : FiniteLayout P s k) : List (Region P [R0]) :=
  (List.finRange n).flatMap fun K =>
    (List.finRange (l.chargeRows+1)).flatMap fun row =>
      ((List.finRange 7).flatMap fun field => (List.finRange 4).map (l.boundAt K row field)) ++
      (List.finRange 4).map (l.modeAt K row)

/-- Check every corner of each declared mode and the default row on the shared cell tensor. -/
def FiniteLayout.chargeCertificate (l : FiniteLayout P s k) : Certificate P [R0] where
  premise := ⟨[[]], tensorMap [_w,ε] => yieldTensors [ε]⟩
  conclusion := l.chargeRegions.foldr Region.inter ⟨[],.ret .nil⟩

private def slack (ε : ℝ) : Tuple Tensor [R0] := .cons (fun _ => ε) .nil

private theorem appendSlack_eval (f : TensorMap [P] outputs) (w : Tensor P) (ε : ℝ) :
    (appendSlack f).eval (.cons w (slack ε)) = (f.eval (.cons w .nil)).append (slack ε) := by
  rw [appendSlack, TensorMap.pairMaps_eval, TensorMap.pipeMaps_eval]
  rfl

private theorem boundAt_mem (l : FiniteLayout P s k) (K : Fin n) (row : Fin (l.chargeRows+1))
    (field : Fin 7) (corner : Fin 4) : l.boundAt K row field corner ∈ l.chargeRegions := by
  exact List.mem_flatMap.mpr ⟨K,List.mem_finRange K,List.mem_flatMap.mpr
    ⟨row,List.mem_finRange row,List.mem_append_left _ (List.mem_flatMap.mpr
      ⟨field,List.mem_finRange field,List.mem_map.mpr ⟨corner,List.mem_finRange corner,rfl⟩⟩)⟩⟩

private theorem modeAt_mem (l : FiniteLayout P s k) (K : Fin n) (row : Fin (l.chargeRows+1))
    (corner : Fin 4) : l.modeAt K row corner ∈ l.chargeRegions := by
  exact List.mem_flatMap.mpr ⟨K,List.mem_finRange K,List.mem_flatMap.mpr
    ⟨row,List.mem_finRange row,List.mem_append_right _
      (List.mem_map.mpr ⟨corner,List.mem_finRange corner,rfl⟩)⟩⟩

private theorem const_scalar (t : Tensor R0) : t = fun _ => scalarValue t := by
  funext o
  congr 1
  funext i
  exact Fin.elim0 i

private theorem boundAt_eval (l : FiniteLayout P s k) (w : Tensor P) (K : Fin n)
    (row : Fin (l.chargeRows+1)) (field : Fin 7) (corner : Fin 4) (ε : ℝ) :
    (l.boundAt K row field corner).residuals.eval (.cons w (slack ε)) =
      (EntryChargeData.boundResiduals (resolvedRow (l.charges w).keys ((l.toLayout.mesh w).resolved K) row)).eval
        ((l.charges w).checkArgs K row field corner ε) := by
  simp only [FiniteLayout.boundAt, boundRegion, TensorMap.pipeMaps_eval, appendSlack_eval,
    TensorMap.pairMaps_eval, projection_tuple _ w, FiniteLayout.charges, EntryChargeData.Tables.checkArgs,
    Tuple.append]
  congr 1
  simp only [slack, withInputs, inputRefs, liftRefs, withBound, TensorMap.eval, selectTensors,
    Tuple.get, boundInputs, cornerScalar_eval, readScalar_eval]
  rw [const_scalar (project (l.chargeCap K) w)]
  rfl

private theorem modeAt_eval (l : FiniteLayout P s k) (w : Tensor P) (K : Fin n)
    (row : Fin (l.chargeRows+1)) (corner : Fin 4) (ε : ℝ) :
    (l.modeAt K row corner).residuals.eval (.cons w (slack ε)) =
      EntryChargeData.modeResiduals.eval ((l.charges w).modeArgs K row corner ε) := by
  simp only [FiniteLayout.modeAt, modeRegion, TensorMap.pipeMaps_eval, appendSlack_eval,
    projection_tuple _ w, FiniteLayout.charges, EntryChargeData.Tables.modeArgs, Tuple.append]
  congr 1
  simp only [slack, withInputs, inputRefs, liftRefs, withBound, TensorMap.eval, selectTensors,
    Tuple.get, modeInputs, cornerScalar_eval]
  rfl

/-- Replay the packed native residues as the decoded corner and mode checks. -/
theorem FiniteLayout.chargeChecks_of_pass (l : FiniteLayout P s k) (w : Tensor P)
    (pass : IncludedAt w l.chargeCertificate.premise l.chargeCertificate.conclusion) :
    (l.charges w).Checks (l.toLayout.mesh w).resolved ∧ (l.charges w).ModeChecks := by
  have checked (ε : ℝ) (hε : 0 < ε) : ∀ r ∈ l.chargeRegions, r.Mem w (slack ε) := by
    have hp : l.chargeCertificate.premise.Mem w (slack ε) := ⟨fun _ => hε,trivial⟩
    exact member_of_fold _ _ _ _ (pass _ hp)
  constructor
  · intro K row field corner ε hε
    have h := checked ε hε _ (boundAt_mem l K row field corner)
    change allPositive [[],[],[],[],[]] ((l.boundAt K row field corner).residuals.eval (.cons w (slack ε))) at h
    rwa [boundAt_eval] at h
  · intro K row corner ε hε
    have h := checked ε hε _ (modeAt_mem l K row corner)
    change allPositive [[],[],[]] ((l.modeAt K row corner).residuals.eval (.cons w (slack ε))) at h
    rwa [modeAt_eval] at h

theorem FiniteLayout.chargeChecks_of_witness (l : FiniteLayout P s k) (w : l.chargeCertificate.witness) :
    (l.charges w.val).Checks (l.toLayout.mesh w.val).resolved ∧ (l.charges w.val).ModeChecks :=
  l.chargeChecks_of_pass w.val w.property

/-- The charge checks on the shared tensor discharge the charge and leaf
regularity fields for the actual decoded cell-layer entry. -/
theorem FiniteLayout.entry_regularity_of_charge_pass (l : FiniteLayout P s k) (w : Tensor P)
    (pass : IncludedAt w l.chargeCertificate.premise l.chargeCertificate.conclusion)
    (D : CellLayerData k C e m) (same : l.toLayout.mesh w = D.mesh) (mesh : IsCellMesh D.mesh) :
    let Q := l.withCharges w D same
    let R := l.decodeWithPins w D same
    Assembly.EntryChargesRegular Q R ∧ ∀ K ι a b,
      AEStronglyMeasurable (fun p => (R.leaves K).localMatrix ι p a b) (volume.restrict (Q.mesh.box K).rect) ∧
      ∃ c : ℝ, ∀ p ∈ (Q.mesh.box K).rect, ‖(R.leaves K).localMatrix ι p a b‖ ≤ c :=
  l.entry_regularity w D same mesh (l.chargeChecks_of_pass w pass).1

end
end AlpogeBuckmaster.Translation.CellCalculusRecord
