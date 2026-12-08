import Translation.TreeRowNativeFluxProgram
import Translation.TreeRowNativeRead
import Translation.TreeRowNativeTags

namespace AlpogeBuckmaster.Translation.TreeRowNative

open NumericalCertificates RealNode ComplexNode EnergyLeaf Breakdown.CertCell CellCalculus Assembly TreeRowReason
open Breakdown.CellCert.CellFormula
open Breakdown.CellCert.CellCoordinates (keyOf)
open TreeCandidate.Program TreeCandidate.Static
open CellCalculusRecord (FiniteLayout NativeVar)
open private FluxPlan.atPart FluxPlan.partRegions from Translation.TreeRowNativeFluxProgram
open private option_map_refl from Translation.TreeRowNativeTags
noncomputable section

variable {shift : RowShift.Layout n} {l : FiniteLayout Q shift k}
variable {p : TreeCandidate.Static.Plan l}

variable {P : TensorTy} {K : Fin n} {a : NativeVar shift K}

variable (z : Plan p) (columns : Fin p.keys → KeyColumns P)
variable (cell : Values P Q) (tree : Values P p.Data) (inputs : Sources z P) (v : Tensor P)
variable (D : CellLayerData k C e m) (same : l.toLayout.mesh (read cell v) = D.mesh)
variable (J : Fin D.mesh.count) (b : PaperVar l (read cell v) D same J)

variable (keys : p.KeyValues)

local notation "T₀" => TreeCandidate.Packed.tables (p.realize (read cell v) D same keys)
  (p.codes (read cell v) D same keys) (read tree v)
local notation "W" => TreeRowConditions.decodeRows _ T₀ (z.decode (read cell v) D same inputs v keys T₀)
local notation "idx" => nativeCell l (read cell v) D same J
local notation "a₀" => datumEquiv l (read cell v) D same J b

set_option maxHeartbeats 1000000 in
theorem FluxPlan.checks_of_passes (f : FluxPlan p P idx a₀)
    (tag : z.reason idx a₀ = .flux f.choice f.ends)
    (valid : IsCellMesh (l.toLayout.mesh (read cell v)))
    (keyRead : ∀ i, (columns i).Matches v (keys.dictionary i))
    (pass : ∀ r ∈ f.regions z columns cell tree, ∀ ε > 0, r.Mem v (tests (fun _ => 0) ε))
    (rel : (((l.decodeWithPins (read cell v) D same).layouts J).layout b.1.1).RelIndex →
      (((l.decodeWithPins (read cell v) D same).layouts J).layout b.1.1).Datum → ℂ) :
    TreeRowConditions.ReasonChecks W J b rel ((W).reason J b) := by
  let g := f.face
  have checked (i : Fin 2) (imag : Bool) (r : Region P (Tests p.width))
      (hr : r ∈ FluxPlan.partRegions f columns cell i imag) : r ∈ f.regions z columns cell tree := by
    unfold FluxPlan.regions
    simp only [List.mem_append]
    right
    apply List.mem_flatMap.mpr
    refine ⟨i,List.mem_finRange _,?_⟩
    cases imag
    · exact List.mem_append_left _ hr
    · exact List.mem_append_right _ hr
  have parts (i : Fin 2) (imag : Bool) :
      PartAtKey (p.realize (read cell v) D same keys) T₀ f.label
        (.stream (streamEnds (readFace (l := l) cell v idx g.tag) i)) imag (FluxPlan.atPart f i imag) := by
    let partCode := f.part i imag
    let cols := columns partCode.id
    have matched : KeyColumns.Matches cols v (keys.dictionary partCode.id) :=
      keyRead partCode.id
    have key := streamRegions_sound (l := l) cols cell v idx g.tag i _ matched
      (fun r hr => pass _ (checked i imag _ (List.mem_append_left _ hr)))
    exact partCode.partAtKey_of_mem cols v (read cell v) D same keys T₀ rfl f.label imag
      (FluxPlan.atPart f i imag) _ key matched
      (fun r hr => pass _ (checked i imag _ (List.mem_append_right _ hr)))
  have evalLabel :
      (f.choice.decode b.1.1 (keyOf (((l.decodeWithPins (read cell v) D same).layouts J).layout b.1.1) b.2)).label =
      f.label := by
    have eq := datum_label l (read cell v) D same J b
    cases c : f.conjugate <;> simp [FluxPlan.choice, FluxPlan.label, EvaluationChoice.decode, c, eq]
  have sound := fluxChecks_of_passes z cell tree inputs v D same keys T₀ J b g f.basis f.conjugate
    f.ends valid (pass _ (by simp [FluxPlan.regions, g]) 1 zero_lt_one)
    (fun r hr => pass r (by
      unfold FluxPlan.regions
      exact List.mem_append_left _ (List.mem_append_right _ hr)))
    (pass _ (by simp [FluxPlan.regions, g]) 1 zero_lt_one)
    (fun radial => pass _ (by simp [FluxPlan.regions, g, radial]) 1 zero_lt_one)
    (pass _ (by simp [FluxPlan.regions, g]))
    (fun x j => (packedRow_paper l (read cell v) D same p tree v keys _ J x j).symm)
    (fun i => by
      change PartAtKey _ _ (f.choice.decode _ _).label _ false _ ∧
        PartAtKey _ _ (f.choice.decode _ _).label _ true _
      rw [evalLabel]
      exact ⟨parts i false,parts i true⟩)
  have decoded : (W).reason J b = .flux
      ⟨f.choice.decode b.1.1 (keyOf (((l.decodeWithPins (read cell v) D same).layouts J).layout b.1.1) b.2),
        (fun i => (f.ends i).1),(fun i => (f.ends i).2)⟩ := by
    change Code.decode (T := TreeCandidate.decode _ T₀) (z.reason idx a₀) (inputs idx a₀) v b
      (datumEquiv l (read cell v) D same J).symm
      (relationEquiv l (read cell v) D same J b) keys.dictionary (Equiv.refl (Fin p.slaved)) = _
    let prove (c : Code p idx a₀) (src : c.Sources P) (h : c = .flux f.choice f.ends) :
        Code.decode (T := TreeCandidate.decode _ T₀) c src v b (datumEquiv l (read cell v) D same J).symm
          (relationEquiv l (read cell v) D same J b) keys.dictionary (Equiv.refl (Fin p.slaved)) =
        .flux ⟨f.choice.decode b.1.1
          (keyOf (((l.decodeWithPins (read cell v) D same).layouts J).layout b.1.1) b.2),
          (fun i => (f.ends i).1), (fun i => (f.ends i).2)⟩ := by
      subst c
      let flux (re im : Fin 2 → Option (Fin p.slaved)) :
          RowReason (TreeCandidate.decode _ T₀) J b :=
        .flux ⟨f.choice.decode b.1.1
          (keyOf (((l.decodeWithPins (read cell v) D same).layouts J).layout b.1.1) b.2), re, im⟩
      exact congrArg₂ flux (funext fun i => option_map_refl (f.ends i).1)
        (funext fun i => option_map_refl (f.ends i).2)
    exact prove _ _ tag
  rw [decoded]
  exact .flux sound

end
end AlpogeBuckmaster.Translation.TreeRowNative
