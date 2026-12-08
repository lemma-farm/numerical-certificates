import Translation.AssemblyPotentialNativeLocalReplay

namespace AlpogeBuckmaster.Translation.AssemblyPotential

open NumericalCertificates RealNode Breakdown.CertCell Assembly CellCalculus
open CellReductionCredit (scalarAt constant_eval)
open CellReductionPivot (Arithmetic binary_eval power_eval)
open private gradCost from Translation.AssemblyPotentialLocal
noncomputable section

variable {D : CellLayerData k C e m} {R : CellCalculusEntry D}
    {A : AssemblyEntry D R} {Q : CouplingEntries D R}

private theorem sqrtRatMap_at (a b : ℤ) (w : Tensor P) :
    scalarAt (sqrtRatMap a b) w = Real.sqrt ((a : ℝ) / (b : ℝ)) := rfl

private theorem gradCostMap_at (w : Tensor P) :
    scalarAt (gradCostMap (P := P)) w = gradCost := by
  simp [gradCostMap, gradCost, binary_eval, Arithmetic.scalar, constant_eval, sqrtRatMap_at]

/-- The correspondence contains only scalar projections and fixed indices.
Band inequalities are checked separately at the entry-charge corners. -/
structure LocalOperands.Matches (s : LocalOperands P n) (w : Tensor P)
    (A : AssemblyEntry D R) (Q : CouplingEntries D R) (cell : Fin D.mesh.count → Fin n) : Prop where
  header : ∀ K j, let q := Q.potential K
    scalarAt (s.header (cell K) j) w =
    ![q.length,q.epsLength,q.epsStrain,q.epsGrad,q.highStrain,q.highGrad,q.youngCurl,q.youngStrain,
      q.youngVel,q.longStrain,q.longGrad,q.longBalance] j
  errors : ∀ K j, let err := D.modelErrors K
    scalarAt (s.errors (cell K) j) w = ![err.strainHigh,err.vorticityGradHigh,err.strain,err.vorticityGrad] j
  mode : ∀ K ι j, let b := A.blocks K
    scalarAt (s.mode (cell K) ι (![3,4,5,11,12] j)) w =
      ![b.potentialStrainCost ι,b.potentialVelCost ι,b.potentialCurlCost ι,b.bandCurlAllowance ι,
        b.bandVelAllowance ι] j
  leaf : ∀ K (ι : D.mesh.resolved K) j, let v := R.leaves K
    scalarAt (s.leaf (cell K) ι.val j) w =
      ![v.strainAbsorb ι.val,v.velocityAbsorb ι.val,v.curlAbsorb ι.val,v.boxPairCurl ι.val,v.boxPairStrain ι.val,
        v.boxPairVelocity ι.val] j
  balance : ∀ K ι j, let q := Q.potential K
    scalarAt (s.balance (cell K) ι j) w = ![q.strainBalance ι,q.velBalance ι] j
  group : ∀ K (g : Fin (Q.potential K).groupCount) j, let q := Q.potential K
    scalarAt (s.group (cell K) g.val j) w =
      ![q.groupStrain g,q.groupGrad g,q.groupBalance g,q.groupVel g,q.groupKappa g,q.groupCurl g] j
  radius : ∀ K, scalarAt (s.radius (cell K)) w = rHatMax D K
  long : ∀ K, R.long K = CellModelSplit.zeroLong (s.longCut (cell K))
  potentialCut : ∀ K, s.potentialCut (cell K) = (Q.potential K).longCut
  groups : ∀ K, s.groups (cell K) = (Q.potential K).groupCount
  resolved : ∀ K, s.resolved (cell K) = D.mesh.resolved K
  band : ∀ K, s.band (cell K) = D.mesh.band K

variable (s : LocalOperands P n) (w : s.certificate.witness) (cell : Fin D.mesh.count → Fin n)
    (h : s.Matches w.val A Q cell)

include h in
private theorem localCurl_at (K : Fin D.mesh.count) (ι : ℤ × ℤ) :
    scalarAt (s.localCurlMap (cell K) ι) w.val = localCurl (Q.potential K) ι := by
  unfold LocalOperands.localCurlMap LocalOperands.longFactorMap localCurl longFactor
  rw [h.potentialCut K]
  split <;> simp [binary_eval, Arithmetic.scalar, h.header, constant_eval]

include h in
private theorem localGrad_at (K : Fin D.mesh.count) (ι : ℤ × ℤ) :
    scalarAt (s.localGradMap (cell K) ι) w.val = localGrad (Q.potential K) ι := by
  unfold LocalOperands.localGradMap LocalOperands.longFactorMap localGrad longFactor
  rw [h.potentialCut K]
  split <;> simp [binary_eval, Arithmetic.scalar, h.header, constant_eval]

include h in
/-- Fixed scalar tests and the separately checked corner charges give all
local potential budgets on the original assembly and coupling. -/
theorem LocalOperands.sound
    (band : ∀ K (ι : D.mesh.band K), ∀ p ∈ (D.mesh.box K).rect,
      let r := R.entryCharges K ι.val
      AssemblyRows.WeakMargins (![r.curlCharge p - bandCurlDemand A Q K ι.val,
        r.gradCharge p - bandGradDemand A Q K ι.val,r.velCharge p - bandVelDemand A Q K ι.val] :
        Fin 3 → ℝ)) :
    LocalChecks A Q where
  strict K := by
    let q := Q.potential K
    have eq : (fun i => scalarAt (s.strictHeader (cell K) i) w.val) =
        (![q.length,q.epsLength,q.youngCurl,q.youngStrain,q.youngVel,q.longBalance] : Fin 6 → ℝ) := by
      funext i
      fin_cases i <;> exact h.header K _
    change AssemblyRows.StrictMargins (![q.length,q.epsLength,q.youngCurl,q.youngStrain,q.youngVel,q.longBalance] : Fin 6 → ℝ)
    rw [← eq]
    exact s.strictHeader_of_witness w (cell K)
  weak K := by
    convert s.weakHeader_of_witness w (cell K) using 1
    funext i
    fin_cases i <;>
      simp [LocalOperands.weakHeader,binary_eval,Arithmetic.scalar,h.header,h.errors,
        constant_eval,h.potentialCut,h.long,CellModelSplit.zeroLong]
  balance K ι := by
    have hm : ι.val ∈ s.resolved (cell K) := by
      rw [h.resolved K]
      exact ι.property
    convert s.balance_of_witness w (cell K) hm using 1
    funext i
    exact (h.balance K ι.val i).symm
  groupStrict K := by
    refine ⟨fun o => ?_,trivial⟩
    let i := (Fintype.equivFin (Fin (Q.potential K).groupCount)).symm (o 0)
    let j := i.cast (h.groups K).symm
    change 0 < (Q.potential K).groupBalance i
    have hp := (s.groupStrict_of_witness w (cell K)).pos j
    simpa [j,h.group K i 2] using hp
  groupWeak K i := by
    let j := i.cast (h.groups K).symm
    convert s.groupWeak_of_witness w (cell K) j using 1
    funext b
    fin_cases b <;> simp [j,LocalOperands.weakGroup,binary_eval,power_eval,Arithmetic.scalar,
      h.group,sqrtRatMap_at,constant_eval]
  resolved K ι := by
    have hm : ι.val ∈ s.resolved (cell K) := by
      rw [h.resolved K]
      exact ι.property
    convert s.resolvedCost_of_witness w (cell K) hm using 1
    funext i
    have hc : scalarAt (s.mode (cell K) ι.val 3) w.val = (A.blocks K).potentialStrainCost ι.val :=
      h.mode K ι.val 0
    have hv : scalarAt (s.mode (cell K) ι.val 4) w.val = (A.blocks K).potentialVelCost ι.val :=
      h.mode K ι.val 1
    have ht : scalarAt (s.mode (cell K) ι.val 5) w.val = (A.blocks K).potentialCurlCost ι.val :=
      h.mode K ι.val 2
    fin_cases i <;> simp [LocalOperands.resolvedCost,binary_eval,Arithmetic.scalar,h.header,
      h.leaf K ι,h.balance,h.radius,gradCostMap_at,constant_eval,
      localCurl_at s w cell h,localGrad_at s w cell h,
      hc,hv,ht]
  allowance K ι := by
    have hm : ι.val ∈ s.band (cell K) := by
      rw [h.band K]
      exact ι.property
    convert s.allowance_of_witness w (cell K) hm using 1
    funext i
    have mode := h.mode K ι.val
    fin_cases i
    · exact (mode 3).symm
    · exact (mode 4).symm
  band := band

end
end AlpogeBuckmaster.Translation.AssemblyPotential
