import Certificate.CellLeafData
import Translation.EnergyLeafLowSlots
import Translation.WeightEnclosure

namespace AlpogeBuckmaster.Translation.CellLeaf
open NumericalCertificates RealNode ComplexNode Breakdown.CertCell Breakdown.CertCell.CellCalculus
noncomputable section

def projected (f : TensorMap [P] [Q]) (w : Tensor P) : Tensor Q :=
  (f.eval (.cons w .nil)).get .here

def floorVector (s : Layout P n) (w : Tensor P) (K : Fin n) (i : CellMesh.Key) : Tensor (Vec 5) :=
  if h : WeightEnclosure.labelRepresentative i ∈ (s.mesh.cells K).resolved.image WeightEnclosure.labelRepresentative
  then projected (s.floors K ⟨_,h⟩) w else fun _ => 0

def penaltyVector (s : Layout P n) (w : Tensor P) (K : Fin n) (i : CellMesh.Key) : Tensor (Vec 6) :=
  if h : i ∈ (s.mesh.cells K).resolved then projected (s.field K ⟨i,h⟩).penalties w else fun _ => 0

def localMatrix (s : Layout P n) (w : Tensor P) (K : Fin n) (i : CellMesh.Key)
    (p : ℝ × ℝ) : Matrix (Fin 12) (Fin 12) ℂ :=
  if h : i ∈ (s.mesh.cells K).resolved
  then EnergyLeaf.decodeLocalCoefficients (projected (s.field K ⟨i,h⟩).coefficients w) p else 0

theorem floorVector_of_mem (s : Layout P n) (w : Tensor P) (K : Fin n) (i : CellMesh.Key)
    (h : i ∈ (s.mesh.cells K).resolved) :
    floorVector s w K i = projected (s.floors K ⟨_, Finset.mem_image_of_mem _ h⟩) w := by
  simp [floorVector, Finset.mem_image_of_mem _ h]

theorem penaltyVector_of_mem (s : Layout P n) (w : Tensor P) (K : Fin n) (i : CellMesh.Key)
    (h : i ∈ (s.mesh.cells K).resolved) :
    penaltyVector s w K i = projected (s.field K ⟨i,h⟩).penalties w := by simp [penaltyVector,h]

theorem localMatrix_of_mem (s : Layout P n) (w : Tensor P) (K : Fin n) (i : CellMesh.Key)
    (h : i ∈ (s.mesh.cells K).resolved) (p : ℝ × ℝ) :
    localMatrix s w K i p = EnergyLeaf.decodeLocalCoefficients
      (projected (s.field K ⟨i,h⟩).coefficients w) p := by simp [localMatrix,h]

theorem floorVector_neg (s : Layout P n) (w : Tensor P) (K : Fin n) (i : CellMesh.Key) :
    floorVector s w K (-i) = floorVector s w K i := by
  simp only [floorVector, WeightEnclosure.labelRepresentative_neg]

def decode (s : Layout P n) (w : Tensor P) (K : Fin n) : LeafValues where
  hessFloor i := floorVector s w K i (vecCoord 0)
  curlHessFloor i := floorVector s w K i (vecCoord 1)
  localMatrix := localMatrix s w K
  curlAbsorb i := floorVector s w K i (vecCoord 2)
  strainAbsorb i := floorVector s w K i (vecCoord 3)
  velocityAbsorb i := floorVector s w K i (vecCoord 4)
  boxCurl i := penaltyVector s w K i (vecCoord 0)
  boxStrain i := penaltyVector s w K i (vecCoord 1)
  boxVelocity i := penaltyVector s w K i (vecCoord 2)
  boxPairCurl i := penaltyVector s w K i (vecCoord 3)
  boxPairStrain i := penaltyVector s w K i (vecCoord 4)
  boxPairVelocity i := penaltyVector s w K i (vecCoord 5)

def withLeaves (s : Layout P n) (w : Tensor P) {D : CellLayerData k C nE nM}
    (count : D.mesh.count = n) (R : CellCalculusEntry D) : CellCalculusEntry D :=
  { R with leaves := fun K => decode s w (Fin.cast count K) }

theorem symmetric (s : Layout P n) (w : Tensor P) (K : Fin n) (i : CellMesh.Key) :
    let L := decode s w K
    L.hessFloor (-i) = L.hessFloor i ∧ L.curlHessFloor (-i) = L.curlHessFloor i ∧
      L.curlAbsorb (-i) = L.curlAbsorb i ∧ L.strainAbsorb (-i) = L.strainAbsorb i ∧
      L.velocityAbsorb (-i) = L.velocityAbsorb i := by simp [decode, floorVector_neg]

end
end AlpogeBuckmaster.Translation.CellLeaf
