import Translation.AssemblyCellBlockStatic
import Translation.AssemblyRowBand

namespace AlpogeBuckmaster.Translation.AssemblyRows
open Breakdown.CertCell Assembly
noncomputable section

variable {D : CellLayerData k C e m} {R : CellCalculus.CellCalculusEntry D}

private abbrev CrossModes (D : CellLayerData k C e m) (K : Fin D.mesh.count) :=
  ↥(D.mesh.band K ∪ D.mesh.resolved K)

private def crossDegreeAt (A : AssemblyEntry D R) (K : Fin D.mesh.count)
    (i : Fin (A.blocks K).rowCount) (ι : CrossModes D K) (a : Fin 3) : ℕ :=
  max (D.model.velocity.comp K ((A.blocks K).rowLabel i - ι.1) a).deg
    (D.model.vorticity.comp K ((A.blocks K).rowLabel i - ι.1) a).deg

/-- Finite supremum over exactly the slices used by the resolved and band rows. -/
def gatheredCrossDegree (A : AssemblyEntry D R) (K : Fin D.mesh.count) : ℕ :=
  max (Finset.univ.sup (fun p : Fin (A.blocks K).rowCount × Fin 3 =>
    (rowTestPoly D K (A.blocks K) p.1 p.2).deg))
    (Finset.univ.sup (fun p : Fin (A.blocks K).rowCount × CrossModes D K × Fin 3 =>
      crossDegreeAt A K p.1 p.2.1 p.2.2))

theorem gatheredCrossBounds (A : AssemblyEntry D R) :
    CrossDegreeBounds A (gatheredCrossDegree A) where
  test K i a := (Finset.le_sup (f := fun p : Fin (A.blocks K).rowCount × Fin 3 =>
      (rowTestPoly D K (A.blocks K) p.1 p.2).deg) (Finset.mem_univ (i,a))).trans (le_max_left _ _)
  velocity K i ι hi a :=
    (le_max_left _ _).trans <| (Finset.le_sup (f := fun p : Fin (A.blocks K).rowCount × CrossModes D K × Fin 3 =>
      crossDegreeAt A K p.1 p.2.1 p.2.2) (Finset.mem_univ (i,⟨ι,hi⟩,a))).trans (le_max_right _ _)
  vorticity K i ι hi a :=
    (le_max_right _ _).trans <| (Finset.le_sup (f := fun p : Fin (A.blocks K).rowCount × CrossModes D K × Fin 3 =>
      crossDegreeAt A K p.1 p.2.1 p.2.2) (Finset.mem_univ (i,⟨ι,hi⟩,a))).trans (le_max_right _ _)

end
end AlpogeBuckmaster.Translation.AssemblyRows
