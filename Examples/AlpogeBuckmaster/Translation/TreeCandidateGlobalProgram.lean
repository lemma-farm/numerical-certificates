import Translation.TreeCandidateProgramTools
import Translation.TreeCandidateIntVector
import Translation.TreeCandidatePack
import Translation.TreeRowConditionsGlobal

namespace AlpogeBuckmaster.Translation.TreeCandidate.Packed
open NumericalCertificates RealNode ComplexNode Breakdown.CertCell
open TreeCandidate.Program
open TreeRowConditions (globalResidual GlobalPasses)
open private residualArgs addresses from Translation.TreeRowConditionsGlobal
noncomputable section

variable {D : CellLayerData k C nE nM} {R : CellCalculus.CellCalculusEntry D}

/-- The four scalars project from the same data as the signed tree. -/
structure GlobalScalars (P : TensorTy) where
  coercivity : Values P R0
  multiplierWeight : Values P R0
  pinWeight : Values P R0
  error : Values P R0

def scalarValue (f : Values P R0) (w : Tensor P) : ℝ :=
  Program.read f w (fun i => Fin.elim0 i)

private abbrev StaticInputs (k n : ℕ) := [Mat n n,Flags k,Flags k,R0,R0,R0,R0]

def kappaAddress (s : Layout R) (κ : Fin k → Fin s.slaved) (i : Fin k) : Fin s.width :=
  finSumFinEquiv (.inl (κ i))

def zetaAddress (s : Layout R) (ζ : Fin k → Fin s.free) (i : Fin k) : Fin s.width :=
  finSumFinEquiv (.inr (ζ i))

private def globalSources (s : Layout R) (c : Codes s) (tree : Values P (Data s c))
    (κ : Fin k → Fin s.slaved) (ζ : Fin k → Fin s.free) (a : GlobalScalars P) :
    Tuple (Values P) (StaticInputs k s.width) :=
  .cons (tree.pipeMaps (globalMap s c))
    (.cons (tree.pipeMaps (intVector (fun i => (kappaAddress s κ i).val)))
      (.cons (tree.pipeMaps (intVector (fun i => (zetaAddress s ζ i).val)))
        (.cons a.coercivity (.cons a.multiplierWeight (.cons a.pinWeight (.cons a.error .nil))))))

private def globalArgs (s : Layout R) (c : Codes s) (tree : Values P (Data s c))
    (κ : Fin k → Fin s.slaved) (ζ : Fin k → Fin s.free) (a : GlobalScalars P) :
    TensorMap (P :: Tests s.width) [Mat s.width s.width,Flags k,Flags k,R0,R0,R0,R0,Vec s.width,R0] :=
  (static (collect (globalSources s c tree κ ζ a))).pairMaps (vector.pairMaps slack)

def globalCheck (s : Layout R) (c : Codes s) (tree : Values P (Data s c))
    (κ : Fin k → Fin s.slaved) (ζ : Fin k → Fin s.free) (a : GlobalScalars P) :
    Region P (Tests s.width) :=
  fromKernel (ss := [[]]) (globalArgs s c tree κ ζ a) (globalResidual k s.width)

abbrev globalCertificate (s : Layout R) (c : Codes s) (tree : Values P (Data s c))
    (κ : Fin k → Fin s.slaved) (ζ : Fin k → Fin s.free) (a : GlobalScalars P) :
    Certificate P (Tests s.width) where
  premise := ⟨[[]], Program.slack⟩
  conclusion := globalCheck s c tree κ ζ a

private theorem readPipe (f : Values P A) (g : Values A B) (w : Tensor P) :
    Program.read (f.pipeMaps g) w = Program.read g (Program.read f w) := by
  unfold Program.read
  rw [TensorMap.pipeMaps_eval, readTuple f w]
  rfl

private theorem scalar_read (f : Values P R0) (w : Tensor P) :
    Program.read f w = fun _ => scalarValue f w := by
  funext o
  apply congrArg (Program.read f w)
  funext i
  exact Fin.elim0 i

private theorem globalArgs_eval (s : Layout R) (c : Codes s) (tree : Values P (Data s c))
    (κ : Fin k → Fin s.slaved) (ζ : Fin k → Fin s.free) (a : GlobalScalars P)
    (w : Tensor P) (x : Fin s.width → ℝ) (ε : ℝ) :
    (globalArgs s c tree κ ζ a).eval (.cons w (tests x ε)) =
      residualArgs (tables s c (Program.read tree w)).global (kappaAddress s κ) (zetaAddress s ζ)
        (scalarValue a.coercivity w) (scalarValue a.multiplierWeight w)
        (scalarValue a.pinWeight w) (scalarValue a.error w) x ε := by
  simp only [globalArgs, TensorMap.pairMaps_eval, static_eval, globalSources, collect_cons_eval]
  rw [readPipe, readPipe, readPipe]
  have κ_eq : Program.read (intVector (fun i => (kappaAddress s κ i).val)) (Program.read tree w) =
      addresses (kappaAddress s κ) := intVector_read _ _
  have ζ_eq : Program.read (intVector (fun i => (zetaAddress s ζ i).val)) (Program.read tree w) =
      addresses (zetaAddress s ζ) := intVector_read _ _
  rw [κ_eq, ζ_eq, scalar_read a.coercivity, scalar_read a.multiplierWeight,
    scalar_read a.pinWeight, scalar_read a.error]
  rfl

private theorem scalarPositive (a : Tuple Tensor [R0]) (h : allPositive [[]] a) :
    ∀ o, 0 < a.get .here o := by
  cases a with
  | cons a tail => cases tail; exact h.1

attribute [local irreducible] allPositive Region.Mem

set_option maxHeartbeats 450000 in
theorem globalPass_of_mem (s : Layout R) (c : Codes s) (tree : Values P (Data s c))
    (κ : Fin k → Fin s.slaved) (ζ : Fin k → Fin s.free) (a : GlobalScalars P) (w : Tensor P)
    (pass : ∀ x ε, 0 < ε → (globalCheck s c tree κ ζ a).Mem w (tests x ε)) :
    GlobalPasses (tables s c (Program.read tree w)).global (kappaAddress s κ) (zetaAddress s ζ)
      (scalarValue a.coercivity w) (scalarValue a.multiplierWeight w)
      (scalarValue a.pinWeight w) (scalarValue a.error w) := by
  unfold GlobalPasses
  intro x ε he o
  let f := globalResidual k s.width
  let q := tests x ε
  let args := globalArgs s c tree κ ζ a
  have h : allPositive [[]] (f.eval (args.eval (.cons w q))) :=
    (kernel_mem (ss := [[]]) args f w q).1 (pass x ε he)
  have checked := Eq.mp (congrArg (fun t => allPositive [[]] (f.eval t))
    (globalArgs_eval s c tree κ ζ a w x ε)) h
  exact scalarPositive _ checked o

attribute [local irreducible] globalCheck GlobalPasses

set_option maxHeartbeats 450000 in
/-- Passing the finite residual gives the global row comparison on the very
matrix installed by the packed signed tree. -/
theorem global_of_witness (s : Layout R) (c : Codes s) (tree : Values P (Data s c))
    (κ : Fin k → Fin s.slaved) (ζ : Fin k → Fin s.free) (a : GlobalScalars P)
    (w : (globalCertificate s c tree κ ζ a).witness) :
    GlobalPasses (tables s c (Program.read tree w.val)).global (kappaAddress s κ) (zetaAddress s ζ)
      (scalarValue a.coercivity w.val) (scalarValue a.multiplierWeight w.val)
      (scalarValue a.pinWeight w.val) (scalarValue a.error w.val) := by
  have h (x : Fin s.width → ℝ) (ε : ℝ) (he : 0 < ε) :
      (globalCheck s c tree κ ζ a).Mem w.val (tests x ε) := by
    have prem : (globalCertificate s c tree κ ζ a).premise.Mem w.val (tests x ε) := by
      unfold Region.Mem allPositive
      refine ⟨fun _ => he, ?_⟩
      unfold allPositive
      trivial
    exact w.property (tests x ε) prem
  exact globalPass_of_mem s c tree κ ζ a w.val h

end
end AlpogeBuckmaster.Translation.TreeCandidate.Packed
