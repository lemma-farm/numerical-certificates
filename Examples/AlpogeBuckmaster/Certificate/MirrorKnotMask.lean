import Certificate.ShiftEnclosure

namespace AlpogeBuckmaster.Translation.ProfileField
open NumericalCertificates RealNode ShiftEnclosure

private abbrev KnotInputs (n : ℕ) := [Vec n, R0, R0, R0]

private def nonzeroFactor (a : Expr V .real) : Expr V .real := a/a

private def productMask (a b : TensorMap Γ [R0]) : TensorMap Γ [R0] :=
  pipeMaps (pairMaps a b) (tensorMap [u,v] =>
    letTensor out : R0 := ∑ᵀ over [u,v] => u*v;
    yieldTensors [out])

private def allFactors (f : α → TensorMap (KnotInputs n) [R0]) : List α → TensorMap (KnotInputs n) [R0]
  | [] => tensorMap [_w,_r,_z,_L] =>
    letTensor out : R0 := ∑ᵀ over [] => 1;
    yieldTensors [out]
  | j::js => productMask (f j) (allFactors f js)

private def sphereFactor (j : ℕ) : TensorMap (KnotInputs n) [R0] :=
  tensorMap [w,r,_z,L] =>
    letTensor b : R0 := readAt w j;
    letTensor out : R0 := ∑ᵀ over [r,L,b] => nonzeroFactor (r-L*b/(1-b));
    yieldTensors [out]

private def coneFactor (j : ℕ) : TensorMap (KnotInputs n) [R0] :=
  tensorMap [w,r,z,_L] =>
    letTensor b : R0 := readAt w j;
    letTensor out : R0 := ∑ᵀ over [r,z,b] =>
      nonzeroFactor (z-b*r)*nonzeroFactor (-z-b*r);
    yieldTensors [out]

private def splineFactors (t x : JetSpline.Axis) : TensorMap (KnotInputs (JetSpline.Data t x).shape.head!) [R0] :=
  productMask
    (allFactors (fun i : Fin (t.cells+1) => sphereFactor i.val) (List.finRange _))
    (allFactors (fun i : Fin (x.cells+1) => coneFactor (t.cells+1+i.val)) (List.finRange _))

private def splineMask (t x : JetSpline.Axis) (j : ℕ) : TensorMap (KnotInputs n) [R0] :=
  pipeMaps (tensorMap [w,r,z,L] =>
    letTensor jet : JetSpline.Data t x := slice w j;
    yieldTensors [jet,r,z,L])
    (splineFactors t x)

private def gridMask (c : Chart) (g : ProfileKey.MeshLayout) : TensorMap (KnotInputs n) [R0] :=
  productMask (splineMask g.radialT g.radialX (header c))
    (splineMask g.polarT g.polarX (header c + (JetSpline.Data g.radialT g.radialX).shape.head!))

private def memberMask (c : Chart) (r : Member) : TensorMap (KnotInputs (r.localSize c)) [R0] :=
  match r with
  | .nonaxis g .. | .axis g .. => gridMask c g

private def memberAt (c : Chart) (offset : ℕ) (rep : Member) : TensorMap (KnotInputs n) [R0] :=
  pipeMaps (tensorMap [w,r,z,L] =>
    letTensor localW : rep.localData c := gather c rep offset w;
    yieldTensors [localW,r,z,L])
    (memberMask c rep)

private def memberFactors (c : Chart) (offset : ℕ) : List Member → TensorMap (KnotInputs n) [R0]
  | [] => allFactors (fun _ : Unit => sphereFactor 0) []
  | r::rs => productMask (memberAt c offset r) (memberFactors c (offset+r.width) rs)

private def knotGeometry (c : Chart) (rs : List Member) :
    TensorMap [Data c rs, Vec 3] (KnotInputs (Data c rs).shape.head! ++ [R0]) :=
  tensorMap [w,y] =>
    letTensor L : R0 := readAt w 0;
    letTensor sq : R0 := normSq y;
    letTensor r : R0 := ∑ᵀ over [sq] => Expr.sqrt sq;
    letTensor x : R0 := readAt y 0;
    letTensor u : R0 := readAt y 1;
    letTensor z : R0 := readAt y 2;
    letTensor axisEquator : R0 := ∑ᵀ over [x,u,z] =>
      nonzeroFactor (x^2+u^2) * nonzeroFactor z;
    yieldTensors [w,r,z,L,axisEquator]

/-- Exact indicator of the complement of the paper's mirror-knot set. -/
def knotMask (c : Chart) (rs : List Member) : TensorMap [Data c rs, Vec 3] [R0] :=
  pipeMaps (knotGeometry c rs) (productMask
    (pipeMaps (tensorMap [w,r,z,L,_axis] => yieldTensors [w,r,z,L])
      (productMask (sphereFactor (header c)) (memberFactors c (common c) rs)))
    (tensorMap [_w,_r,_z,_L,axis] => yieldTensors [axis]))

end AlpogeBuckmaster.Translation.ProfileField
