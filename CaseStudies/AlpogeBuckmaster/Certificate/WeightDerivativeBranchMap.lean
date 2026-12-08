import Certificate.ChartBoundPoint
import Certificate.WeightEnclosureNonnegative
import Certificate.JetSelected

namespace AlpogeBuckmaster.Translation.WeightEnclosure
open NumericalCertificates RealNode ComplexNode Splines

abbrev DerivativeQuery (width : ℕ) := [CVec width,Vec 3]

abbrev BranchInputs (nt nx dt dx : ℕ) :=
  [Coeffs nt nx dt dx,Vec (nt+1),Vec (nx+1),Vec 3,R0,R0,R0,R0]

private def derivativeTables (b : ScalarBlock width) :
    TensorMap (DerivativeQuery width) (ScalarInputs b) :=
  let packed : TensorMap (DerivativeQuery width) [CVec width,R0] :=
    tensorMap [w,_y] =>
      letTensor seed : R0 := ∑ᵀ over [] => 0;
      yieldTensors [w,seed]
  (packed.pipeMaps (scalarArgs b)).pipeMaps
    (JoinedScalar.unpack b.radial b.upper b.lower b.radialDegree b.upperDegree b.lowerDegree)

private def derivativePoint (length : Fin width) : TensorMap (DerivativeQuery width) [Vec 3,R0] :=
  tensorMap [w,y] =>
    letTensor L : R0 := CellRows.endpoint w length.val;
    yieldTensors [y,L]

private abbrev PhysicalInputs := [R0,R0,R0,R0,R0,R0,Vec 3,R0]

private def derivativePhysical (length : Fin width) :
    TensorMap (DerivativeQuery width) PhysicalInputs :=
  (boundCoordinates length length).pairMaps (derivativePoint length)

def upperBranchInputs (length : Fin width) (b : ScalarBlock width) :
    TensorMap (DerivativeQuery width) (BranchInputs b.radial b.upper b.radialDegree b.upperDegree) :=
  let select : TensorMap (ScalarInputs b ++ PhysicalInputs)
      (BranchInputs b.radial b.upper b.radialDegree b.upperDegree) :=
    tensorMap [tk,xk,_xl,c,_cl,_seed,_r,z,t,x,_negx,_atOrigin,y,L] =>
      yieldTensors [c,tk,xk,y,L,t,x,z]
  ((derivativeTables b).pairMaps (derivativePhysical length)).pipeMaps select

def lowerBranchInputs (length : Fin width) (b : ScalarBlock width) :
    TensorMap (DerivativeQuery width) (BranchInputs b.radial b.lower b.radialDegree b.lowerDegree) :=
  let select : TensorMap (ScalarInputs b ++ PhysicalInputs)
      (BranchInputs b.radial b.lower b.radialDegree b.lowerDegree) :=
    tensorMap [tk,_xu,xk,_cu,c,_seed,_r,z,t,_x,negx,_atOrigin,y,L] =>
      letTensor negz : R0 := ∑ᵀ over [z] => -z;
      yieldTensors [c,tk,xk,y,L,t,negx,negz]
  ((derivativeTables b).pairMaps (derivativePhysical length)).pipeMaps select

private def knotValue (k : Slot Γ (Vec (n+1))) (i : Fin (n+1)) : Step Γ R0 :=
  ∑ᵀ over [k[h] as b] => δ[h,.integer i.val]*b

private def incidentExpr (tl tr xl xr t x z : Expr V .real) : Expr V .real :=
  JetSpline.nonnegativeSide z * JetSpline.nonnegativeSide (t-tl) *
    JetSpline.nonnegativeSide (tr-t) * JetSpline.nonnegativeSide (x-xl) *
    JetSpline.nonnegativeSide (xr-x)

private abbrev IncidentInputs := [R0,R0,R0,R0,R0,R0,R0]

private def branchIncidentInputs (i : Fin nt) (j : Fin nx) :
    TensorMap (BranchInputs nt nx dt dx) IncidentInputs :=
  tensorMap [_c,tk,xk,_y,_L,t,x,z] =>
    letTensor tl : R0 := knotValue tk i.castSucc;
    letTensor tr : R0 := knotValue tk i.succ;
    letTensor xl : R0 := knotValue xk j.castSucc;
    letTensor xr : R0 := knotValue xk j.succ;
    yieldTensors [tl,tr,xl,xr,t,x,z]

private def branchIncidentRows : TensorMap IncidentInputs [R0] :=
  tensorMap [tl,tr,xl,xr,t,x,z] =>
    letTensor flag : R0 := ∑ᵀ over [tl,tr,xl,xr,t,x,z] => incidentExpr tl tr xl xr t x z;
    yieldTensors [flag]

/-- Each weak comparison is included, so cells meeting at a knot or the plane
can all contribute to the same majorant. -/
def branchIncident (i : Fin nt) (j : Fin nx) : TensorMap (BranchInputs nt nx dt dx) [R0] :=
  (branchIncidentInputs i j).pipeMaps branchIncidentRows

def maskBranchValue : TensorMap [R0,R0] [R0] :=
  tensorMap [inside,value] =>
    letTensor masked : R0 := ∑ᵀ over [inside,value] => inside * value;
    yieldTensors [masked]

end AlpogeBuckmaster.Translation.WeightEnclosure
