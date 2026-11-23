import Certificate.CellBoxReplay
import Translation.CellMesh

namespace AlpogeBuckmaster.Translation.CellBoxReplay

open NumericalCertificates RealNode Breakdown.CertCell CellCalculus

noncomputable section

variable {n : ℕ} {mesh : CellMesh.Layout n}

def scalarValue (t : Tensor R0) : ℝ := t (fun i => Fin.elim0 i)

def Layout.wallsAt (s : Layout P mesh) (w : Tensor P) : Tensor (CellMesh.Data n) :=
  (s.walls.eval (.cons w .nil)).get .here

def Layout.constantsAt (s : Layout P mesh) (w : Tensor P) (K : Fin n) : Tensor (Vec 4) :=
  ((s.constants K).eval (.cons w .nil)).get .here

def Layout.decode (s : Layout P mesh) (w : Tensor P) (K : Fin n) : BoxConstants where
  sourceWeight := s.constantsAt w K (vecCoord 0)
  secondLength := s.constantsAt w K (vecCoord 1)
  strainSlack := s.constantsAt w K (vecCoord 2)
  orthWeight := s.constantsAt w K (vecCoord 3)
  rowWeight ι := scalarValue (((s.rowMap K ι).eval (.cons w .nil)).get .here)

def Layout.withBoxConstants (s : Layout P mesh) (w : Tensor P) {D : CellLayerData k C nE nM}
    (count : D.mesh.count = n) (R : CellCalculusEntry D) : CellCalculusEntry D :=
  { R with boxConstants := fun K => s.decode w (K.cast count) }

end
end AlpogeBuckmaster.Translation.CellBoxReplay
