import Certificate.WeightEnclosureNonnegative

namespace AlpogeBuckmaster.Translation.WeightEnclosure
open NumericalCertificates Splines ComplexNode RealNode
open TensorMap (pipeMaps pairMaps)

abbrev C0 : TensorTy := ⟨.complex,[]⟩

def coefficientSlot (w : Slot Γ (Coeffs nt nx dt dx))
    (i : Fin nt) (j : Fin nx) (p : Fin (dt+1)) (q : Fin (dx+1)) : Step Γ C0 :=
  ∑ᵀ over [w[a,b,r,z] as c] =>
    c * δ[.integer i.val,a] * δ[.integer j.val,b] * δ[.integer p.val,r] * δ[.integer q.val,z]

def coefficientArgs (i : Fin nt) (j : Fin nx) (p : Fin (dt+1)) (q : Fin (dx+1)) :
    TensorMap [Coeffs nt nx dt dx,C0,R0] [C0,C0,R0] :=
  tensorMap [w,v,ε] =>
    letTensor x : C0 := coefficientSlot w i j p q;
    yieldTensors [x,v,ε]

def equalityRow (anchor : Bool) : TensorMap [C0,C0,R0] [R0] :=
  tensorMap [x,v,ε] =>
    letTensor row : R0 := ∑ᵀ over [x,v,ε] =>
      let diff := x-(if anchor then v else 0)
      ε-(diff.re^2+diff.im^2);
    yieldTensors [row]

def coefficientCheck (i : Fin nt) (j : Fin nx) (p : Fin (dt+1)) (q : Fin (dx+1))
    (anchor : Bool) : Region (Coeffs nt nx dt dx) [C0,R0] :=
  ⟨[[]],pipeMaps (coefficientArgs i j p q) (equalityRow anchor)⟩

def constantCellChecks (i : Fin nt) : List (Region (Coeffs nt nx dt dx) [C0,R0]) :=
  (List.finRange nx).flatMap fun j => (List.finRange (dt+1)).flatMap fun p =>
    (List.finRange (dx+1)).map fun q => coefficientCheck i j p q (p.val == 0 && q.val == 0)

def initialCells (cut : Fin (nt+1)) : List (Fin nt) :=
  (List.finRange nt).filter (fun i => i.val < cut.val)

/-- The internal knots are decoded from the same table, so a cutoff at a knot
only checks cells before that knot. Comparisons use one shared constant. -/
def constantHalfCheck (cut : Fin (nt+1)) :
    Region (Coeffs nt nx dt dx) [C0,R0] :=
  ((initialCells cut).flatMap constantCellChecks).foldr Region.inter ⟨[],.ret .nil⟩

/-- Substitution at the origin uses precisely the monomials of zero radial degree. -/
def flatHalfCheck (first : Fin nt) : Region (Coeffs nt nx dt dx) [C0,R0] :=
  ((List.finRange nx).flatMap fun j => (List.finRange (dx+1)).map fun q =>
    coefficientCheck first j 0 q (q.val == 0)).foldr Region.inter ⟨[],.ret .nil⟩

structure CoreLayout (s : ScalarBlock width) where
  cut : Fin (s.radial+1)
  anchor : Fin width

structure FlatLayout (s : ScalarBlock width) where
  radial_pos : 0 < s.radial
  anchor : Fin width

structure ShapeLayout (s : Layout width c e m) where
  strain : ∀ i, CoreLayout (s.strain i)
  vorticity : ∀ i, CoreLayout (s.vorticity i)
  eps : ∀ i, FlatLayout (s.eps i).weight
  mu : ∀ i, FlatLayout (s.mu i).weight

def anchorSlot (w : Slot Γ (CVec width)) (i : Fin width) : Step Γ C0 :=
  ∑ᵀ over [w[j] as z] => z * δ[.integer i.val,j]

def scalarAnchorArgs (s : ScalarBlock width) (anchor : Fin width) :
    TensorMap [CVec width,R0] (ScalarInputs s ++ [C0]) :=
  let unpack := JoinedScalar.unpack s.radial s.upper s.lower s.radialDegree s.upperDegree s.lowerDegree
  let anchorMap : TensorMap [CVec width,R0] [C0] :=
    tensorMap [w,_ε] =>
      letTensor a : C0 := anchorSlot w anchor;
      yieldTensors [a]
  pairMaps ((scalarArgs s).pipeMaps unpack) anchorMap

def scalarFormUpper (s : ScalarBlock width) (anchor : Fin width)
    (check : Region (Coeffs s.radial s.upper s.radialDegree s.upperDegree) [C0,R0]) :
    Region (CVec width) Tests :=
  let select : TensorMap (ScalarInputs s ++ [C0]) [Coeffs s.radial s.upper s.radialDegree s.upperDegree,C0,R0] :=
    tensorMap [_t,_xu,_xl,u,_l,ε,a] => yieldTensors [u,a,ε]
  ⟨check.shapes,pipeMaps (scalarAnchorArgs s anchor) (pipeMaps select check.residuals)⟩

def scalarFormLower (s : ScalarBlock width) (anchor : Fin width)
    (check : Region (Coeffs s.radial s.lower s.radialDegree s.lowerDegree) [C0,R0]) :
    Region (CVec width) Tests :=
  let select : TensorMap (ScalarInputs s ++ [C0]) [Coeffs s.radial s.lower s.radialDegree s.lowerDegree,C0,R0] :=
    tensorMap [_t,_xu,_xl,_u,l,ε,a] => yieldTensors [l,a,ε]
  ⟨check.shapes,pipeMaps (scalarAnchorArgs s anchor) (pipeMaps select check.residuals)⟩

def readCoreArgs (s : ScalarBlock width) (central : Fin width) :
    TensorMap [CVec width,R0] (ScalarInputs s ++ [R0]) :=
  let unpack := JoinedScalar.unpack s.radial s.upper s.lower s.radialDegree s.upperDegree s.lowerDegree
  let radius : TensorMap [CVec width,R0] [R0] :=
    tensorMap [w,_ε] =>
      letTensor r : R0 := CellRows.endpoint w central;
      yieldTensors [r]
  pairMaps ((scalarArgs s).pipeMaps unpack) radius

def coreRadiusCheck (s : ScalarBlock width) (cut : Fin (s.radial+1)) (central : Fin width) :
    Region (CVec width) Tests :=
  let compare : TensorMap (ScalarInputs s ++ [R0]) [R0] :=
    tensorMap [t,_xu,_xl,_u,_l,ε,r] =>
      letTensor knot : R0 := ∑ᵀ over [t[i]] => δ[i, .integer cut.val] * t;
      letTensor same : R0 := ∑ᵀ over [knot,r,ε] => ε-|knot-r|;
      yieldTensors [same]
  ⟨[[]],pipeMaps (readCoreArgs s central) compare⟩

def scalarCoreCheck (s : ScalarBlock width) (core : CoreLayout s) (central : Fin width) :
    Region (CVec width) Tests :=
  (coreRadiusCheck s core.cut central).inter
    ((scalarFormUpper s core.anchor (constantHalfCheck core.cut)).inter
      (scalarFormLower s core.anchor (constantHalfCheck core.cut)))

def scalarFlatCheck (s : ScalarBlock width) (origin : FlatLayout s) : Region (CVec width) Tests :=
  let first : Fin s.radial := ⟨0,origin.radial_pos⟩
  (scalarFormUpper s origin.anchor (flatHalfCheck first)).inter
    (scalarFormLower s origin.anchor (flatHalfCheck first))

def liftSlack (r : Region (CVec width) Tests) : Region (CVec width) SignTests :=
  let args : TensorMap (CVec width :: SignTests) [CVec width,R0] :=
    tensorMap [w,ε,_u,_v] => yieldTensors [w,ε]
  ⟨r.shapes,args.pipeMaps r.residuals⟩

def weightShapeChecks (s : Layout width c e m) (forms : ShapeLayout s) : List (Region (CVec width) SignTests) :=
  (List.finRange c).flatMap (fun i =>
    [liftSlack (scalarCoreCheck (s.strain i) (forms.strain i) s.centralRadius),
     liftSlack (scalarCoreCheck (s.vorticity i) (forms.vorticity i) s.centralRadius),
     scalarSignCheck (s.strain i)]) ++
  (List.finRange e).flatMap (fun i =>
    [liftSlack (scalarFlatCheck (s.eps i).weight (forms.eps i)),scalarSignCheck (s.eps i).weight]) ++
  (List.finRange m).flatMap (fun i =>
    [liftSlack (scalarFlatCheck (s.mu i).weight (forms.mu i)),scalarSignCheck (s.mu i).weight])

def fullWeightCertificate (s : Layout width c e m) (forms : ShapeLayout s) :
    Certificate (CVec width) SignTests where
  premise := liftSlack (certificate s).premise
  conclusion := (liftSlack (certificate s).conclusion).inter
    ((weightShapeChecks s forms).foldr Region.inter ⟨[],.ret .nil⟩)

end AlpogeBuckmaster.Translation.WeightEnclosure
