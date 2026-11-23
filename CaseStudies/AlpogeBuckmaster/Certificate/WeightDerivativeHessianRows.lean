import Certificate.WeightDerivativeNorms
import Certificate.JetSelected

namespace AlpogeBuckmaster.Translation.WeightEnclosure
open NumericalCertificates RealNode

private def hessianEntry (M : Slot Γ (Mat 3 3)) (i j : Fin 3) : Step Γ R0 :=
  ∑ᵀ over [M[a,b] as z] => δ[a, .integer i.val] * z * δ[.integer j.val, b]

private def axialArgs : TensorMap [Mat 3 3] [R0,R0,R0,R0] :=
  tensorMap [M] =>
    letTensor a : R0 := hessianEntry M 0 0;
    letTensor b : R0 := hessianEntry M 0 2;
    letTensor c : R0 := hessianEntry M 1 1;
    letTensor d : R0 := hessianEntry M 2 2;
    yieldTensors [a,b,c,d]

private def axialResidual : TensorMap [Mat 3 3] [R0] :=
  tensorMap [M] =>
    letTensor xy : R0 := hessianEntry M 0 1;
    letTensor yx : R0 := hessianEntry M 1 0;
    letTensor yz : R0 := hessianEntry M 1 2;
    letTensor zy : R0 := hessianEntry M 2 1;
    letTensor xz : R0 := hessianEntry M 0 2;
    letTensor zx : R0 := hessianEntry M 2 0;
    letTensor err : R0 := ∑ᵀ over [xy,yx,yz,zy,xz,zx] =>
      xy^2+yx^2+yz^2+zy^2+(zx-xz)^2;
    yieldTensors [err]

private def frobeniusNormRows : TensorMap [Mat 3 3] [R0] :=
  tensorMap [M] =>
    letTensor normSq : R0 := ∑ᵀ over [M[i,j]] => M^2;
    letTensor norm : R0 := ∑ᵀ over [normSq] => Expr.sqrt normSq;
    yieldTensors [norm]

private def hessianNormChoice : TensorMap [R0,R0,R0] [R0] :=
  tensorMap [err,axial,frob] =>
    letTensor norm : R0 := ∑ᵀ over [err,axial,frob] =>
      let hasBlock := JetSpline.nonnegativeSide (-err)
      hasBlock * axial + (1-hasBlock) * frob;
    yieldTensors [norm]

/-- Use the spectral norm of the axial block when the Hessian has that block
form, and otherwise use its Frobenius norm. -/
def hessianUpperRows : TensorMap [Mat 3 3] [R0] :=
  (axialResidual.pairMaps ((axialArgs.pipeMaps axialHessianNormRows).pairMaps frobeniusNormRows))
    |>.pipeMaps hessianNormChoice

end AlpogeBuckmaster.Translation.WeightEnclosure
