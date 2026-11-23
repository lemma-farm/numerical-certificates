import Certificate.ComplexNode
import Certificate.ModeCover
import PaperDefinitions

namespace AlpogeBuckmaster.Translation.CellParam

open NumericalCertificates RealNode
open ComplexNode (CMat)
open Breakdown.CellCert.CellFormula

/-- Static choices for the rows and columns of a cell's relation matrix. -/
structure Selection (L : CellLayout) (rows : ℕ) where
  selection : Fin rows → L.RelIndex
  solved : Fin rows ↪ L.Datum
  skeleton : Finset L.Datum

/-- This finite check keeps solved columns out of the skeleton and verifies
that all skeleton entries have the paper's prescribed types. -/
def Selection.Valid (s : Selection L rows) : Prop :=
  (∀ j, s.solved j ∉ s.skeleton) ∧ ∀ d ∈ s.skeleton, L.IsSkeletonDatum d

instance (L : CellLayout) (d : L.Datum) : Decidable (L.IsSkeletonDatum d) := by
  rcases d with _ | _ | _ | _ | _ | _ | _ | _ <;> simp [CellLayout.IsSkeletonDatum] <;> infer_instance

private def datumDecidableEq (L : CellLayout) : DecidableEq L.Datum := by
  unfold CellLayout.Datum CellDatum
  iterate 6 refine @instDecidableEqSum _ _ inferInstance ?_
  exact @instDecidableEqSum _ _ inferInstance inferInstance

instance instDecidableSelectionValid (s : Selection L rows) : Decidable s.Valid := by
  let disjoint : Decidable (∀ j : Fin rows, s.solved j ∉ s.skeleton) :=
    @Fintype.decidableForallFintype _ _ (fun j =>
      @instDecidableNot _ (@Finset.decidableMem _ (datumDecidableEq L) (s.solved j) s.skeleton)) inferInstance
  let typed : Decidable (∀ d ∈ s.skeleton, L.IsSkeletonDatum d) :=
    @Finset.decidableDforallFinset _ s.skeleton _ (fun _ _ => inferInstance)
  exact @instDecidableAnd _ _ disjoint typed

/-- Check a candidate inverse using strict row-sum margins of the residual.
The input A is the actual selected block and B is its proposed right inverse. -/
def inverseCheck (n : ℕ) (valid : Bool) :
    TensorMap [CMat n n,CMat n n] [R0,Vec n] :=
  tensorMap [A,B] =>
    letTensor layout : R0 := ∑ᵀ over [] => if valid then 1 else 0;
    letTensor product : CMat n n := ∑ᵀ (i,j) over [A[i,k],B[k,j]] => A * B;
    letTensor rowError : Vec n := ∑ᵀ (i) over [product[i,j] as p] =>
      |Expr.toComplex (δ[i,j]) - p|;
    letTensor margin : Vec n := ∑ᵀ (i) over [rowError[i] as e] => 1-e;
    yieldTensors [layout,margin]

/-- Both matrices are projected from the same parent witness. -/
def certificate (n : ℕ) (valid : Bool)
    (values : TensorMap [W] [CMat n n,CMat n n]) : Certificate W [] :=
  ModeCover.checked (shapes := [[],[n]]) ⟨[],.ret .nil⟩ values (inverseCheck n valid)

end AlpogeBuckmaster.Translation.CellParam
