import Certificate.ProfileField
import Certificate.Parameters
import Certificate.Frame

namespace AlpogeBuckmaster.Translation.ShiftEnclosure
open NumericalCertificates RealNode ProfileField

structure Layout where
  chart : Chart
  centre : FieldSpec
  tangents : List FieldSpec
  arity : tangents.length = chart.parameters
  refChart : Chart
  refMembers : List Member
  adjoint : Fin chart.parameters → Bool
  /-- The mesh has shells+1 bounded radial intervals, plus the exterior. -/
  shells : Nat

private abbrev k (s : Layout) := s.chart.parameters
private abbrev refC (s : Layout) := { s.refChart with parameters := 0 }
private abbrev family (s : Layout) := FamilyData s.chart s.centre s.tangents
private abbrev reference (s : Layout) := ProfileField.Data (refC s) s.refMembers
private abbrev offRef (s : Layout) := scalarWidth + (family s).shape.head!
abbrev offRadius (s : Layout) := offRef s + (reference s).shape.head!
abbrev offScale (s : Layout) := offRadius s + k s
abbrev offStep (s : Layout) := offScale s + k s
abbrev offKnot (s : Layout) := offStep s + 1
private abbrev n (s : Layout) := s.shells+2
abbrev offCentre (s : Layout) := offKnot s + n s
abbrev offBox (s : Layout) := offCentre s + n s

private abbrev offFrame (s : Layout) := offBox s + n s

/-- The final two row-major matrices store the frame and its right inverse.
All earlier scalar, field, domain and radial-budget offsets are independent of them. -/
abbrev Data (s : Layout) := Vec (offFrame s + 2 * k s * k s)
abbrev Tests (s : Layout) := [R0,Vec (k s),R0,Vec 3,Vec 3]
private abbrev Args (s : Layout) := Data s :: Tests s

def readAt (w : Slot Γ (Vec m)) (j : Nat) : Step Γ R0 :=
  ∑ᵀ over [w[i] as v] => δ[i, .integer j]*v

def slice (w : Slot Γ (Vec m)) (offset : Nat) : Step Γ (Vec l) :=
  ∑ᵀ (i) over [w[j] as v] => δ[j, .integer offset+i]*v

private def maxR (a b : Expr V .real) := (a+b+|a-b|)/2
private def minR (a b : Expr V .real) := (a+b-|a-b|)/2

def flagEntry {m : ℕ} (js : List (Fin m)) (i : Expr V .int) : Expr V .int :=
  js.foldr (fun j acc => δ[i, .integer j.val] + acc) 0

def flags (s : Layout) : Step Γ (Flags (k s)) :=
  ∑ᵀ (i) over [] => flagEntry ((List.finRange (k s)).filter s.adjoint) i

def projectSeed (s : Layout) : TensorMap [Data s,Vec (k s)] [Vec (k s)] :=
  let prepare : TensorMap [Data s,Vec (k s)] [Flags (k s),Vec (k s),Vec (k s),R0,Vec (k s)] :=
    tensorMap [w,z] =>
      letTensor adj : Flags (k s) := flags s;
      letTensor radius : Vec (k s) := slice w (offRadius s);
      letTensor scale : Vec (k s) := slice w (offScale s);
      letTensor stiff : R0 := readAt w ScalarField.stiffRadius.column;
      yieldTensors [adj,radius,scale,stiff,z]
  pipeMaps prepare (Parameters.project (k s))

def domain (s : Layout) : TensorMap (Args s) [Vec (k s)] :=
  pipeMaps (tensorMap [w,_ε,z,_σ,_y,_h] => yieldTensors [w,z]) (projectSeed s)

def normSq (v : Slot Γ (Vec 3)) : Step Γ R0 :=
  ∑ᵀ over [v[i] as z] => z^2

def displacementStep (seed : Slot Γ (Vec 3)) (sq radius : Slot Γ R0) : Step Γ (Vec 3) :=
  ∑ᵀ (i) over [seed[i],sq,radius] => radius * seed / maxR 1 (Expr.sqrt sq)

private abbrev Query (s : Layout) := [Data s,Vec (k s),R0,Vec 3]

def endpoint (base step : Slot Γ (Vec 3)) : Step Γ (Vec 3) :=
  ∑ᵀ (i) over [base[i],step[i]] => base+step

/-- y, y+h', and ‖h'‖, where h' covers the closed ball of the supplied
positive secant radius. Min/max acts only on real magnitudes. -/
def positions (s : Layout) : TensorMap (Args s) [Vec 3,Vec 3,R0] :=
  tensorMap [w,_ε,_z,_σ,y,h] =>
    letTensor radius : R0 := readAt w (offStep s);
    letTensor sq : R0 := normSq h;
    letTensor step : Vec 3 := displacementStep h sq radius;
    letTensor endpt : Vec 3 := endpoint y step;
    letTensor lenSq : R0 := normSq step;
    letTensor len : R0 := ∑ᵀ over [lenSq] => Expr.sqrt lenSq;
    yieldTensors [y,endpt,len]

def referenceArgs (s : Layout) : TensorMap (Query s) [reference s,Vec 0,R0,Vec 3] :=
  tensorMap [w,_q,σ,y] =>
    letTensor block : reference s := slice w (offRef s);
    letTensor z : Vec 0 := ∑ᵀ (i) over [] => 0;
    yieldTensors [block,z,σ,y]

def referenceField (s : Layout) : TensorMap (Query s) [Vec 3] :=
  pipeMaps (referenceArgs s) (ProfileField.evaluate (refC s) s.refMembers)

def familyField (s : Layout) : TensorMap (Query s) [Vec 3] :=
  let sample : TensorMap (Query s) [family s,Vec (k s),R0,Vec 3] := tensorMap [w,q,σ,y] =>
    letTensor block : family s := slice w scalarWidth;
    yieldTensors [block,q,σ,y]
  pipeMaps sample (ProfileField.affine s.chart s.centre s.tangents s.arity)

def zeroQuery (s : Layout) : TensorMap (Query s) (Query s) :=
  tensorMap [w,_q,σ,y] =>
    letTensor z : Vec (k s) := ∑ᵀ (i) over [] => 0;
    yieldTensors [w,z,σ,y]

def differenceStep (a b : Slot Γ (Vec 3)) : Step Γ (Vec 3) :=
  ∑ᵀ (i) over [a[i],b[i]] => a-b

def subtractFields : TensorMap [Vec 3,Vec 3,Vec 3] [Vec 3,Vec 3] :=
  tensorMap [fq,f0,ref] =>
    letTensor centre : Vec 3 := differenceStep f0 ref;
    letTensor box : Vec 3 := differenceStep fq f0;
    yieldTensors [centre,box]

/-- Both differences at one common query use the same centre evaluation. The
reference has its own finite coefficient block and zero parameter dimension. -/
def differences (s : Layout) : TensorMap (Query s) [Vec 3,Vec 3] :=
  pipeMaps (pairMaps (familyField s) (pairMaps (pipeMaps (zeroQuery s) (familyField s)) (referenceField s))) subtractFields

private abbrev PackedQuery (s : Layout) := [Vec (k s),Data s,R0,R0,Vec 3,Vec 3,R0]

def evaluated (s : Layout) : TensorMap (Args s)
    [Vec 3,Vec 3,Vec 3,Vec 3,Data s,R0,Vec 3,R0] :=
  let env : TensorMap (Args s) [Data s,R0,R0] := tensorMap [w,ε,_z,σ,_y,_h] => yieldTensors [w,ε,σ]
  let pack := pairMaps (domain s) (pairMaps env (positions s))
  let left : TensorMap (PackedQuery s) (Query s) :=
    tensorMap [q,w,_ε,σ,y,_yh,_len] => yieldTensors [w,q,σ,y]
  let right : TensorMap (PackedQuery s) (Query s) :=
    tensorMap [q,w,_ε,σ,_y,yh,_len] => yieldTensors [w,q,σ,yh]
  let retain : TensorMap (PackedQuery s) [Data s,R0,Vec 3,R0] :=
    tensorMap [_q,w,ε,_σ,y,_yh,len] => yieldTensors [w,ε,y,len]
  pipeMaps pack (pairMaps (pipeMaps left (differences s)) (pairMaps (pipeMaps right (differences s)) retain))

/-- Linear interpolation on [Rᵢ,Rᵢ₊₁], continued by b_last*(R_last/r)^2.
Differences of clipped coordinates avoid any test on a real-valued index. -/
def envelope (m : Nat) (b knots : Slot Γ (Vec (m+2))) (r : Slot Γ R0) : Step Γ R0 :=
  ∑ᵀ over [b[i] as v,knots[j] as lo,knots[l] as hi,r] =>
    let u := minR 1 (maxR 0 ((r-lo)/(hi-lo)))
    let start := δ[i, 0] * δ[j, 0] * δ[l, 0]
    let change := δ[l, j+1]*(δ[i, l] - δ[i, j])*u
    let tail := δ[i, .integer (m+1)] * δ[j, i] * δ[l, i] *
      ((lo/maxR lo r)^2-1)
    v*(start+change+tail)

def distance (a b : Slot Γ (Vec 3)) : Step Γ R0 :=
  ∑ᵀ over [a[i] as v,b[i] as u] => (v-u)^2

abbrev MarginInputs := [R0,R0,R0,R0,Vec 3,Vec 3,Vec 3,Vec 3,R0,R0]

/-- Read both uniform limits and evaluate both radial bounds at the same base point. -/
def prepareMargins (s : Layout) : TensorMap
    [Vec 3,Vec 3,Vec 3,Vec 3,Data s,R0,Vec 3,R0] MarginInputs :=
  tensorMap [fc,fb,fcEnd,fbEnd,w,ε,y,len] =>
    letTensor cSup : R0 := readAt w ScalarField.centreSup.column;
    letTensor bSup : R0 := readAt w ScalarField.boxSup.column;
    letTensor rr : R0 := normSq y;
    letTensor r : R0 := ∑ᵀ over [rr] => Expr.sqrt rr;
    letTensor knots : Vec (n s) := slice w (offKnot s);
    letTensor cb : Vec (n s) := slice w (offCentre s);
    letTensor bb : Vec (n s) := slice w (offBox s);
    letTensor ce : R0 := envelope s.shells cb knots r;
    letTensor be : R0 := envelope s.shells bb knots r;
    yieldTensors [cSup,bSup,ce,be,fc,fb,fcEnd,fbEnd,len,ε]

def pointwiseMargins : TensorMap MarginInputs [R0,R0,R0,R0] :=
  tensorMap [cSup,bSup,ce,be,fc,fb,fcEnd,fbEnd,len,ε] =>
    letTensor cs : R0 := normSq fc;
    letTensor bs : R0 := normSq fb;
    letTensor cd : R0 := distance fc fcEnd;
    letTensor bd : R0 := distance fb fbEnd;
    letTensor cm : R0 := ∑ᵀ over [cs,cSup,ε] => cSup-Expr.sqrt cs+ε;
    letTensor bm : R0 := ∑ᵀ over [bs,bSup,ε] => bSup-Expr.sqrt bs+ε;
    letTensor cg : R0 := ∑ᵀ over [ce,len,cd,ε] => ce*len-Expr.sqrt cd+ε;
    letTensor bg : R0 := ∑ᵀ over [be,len,bd,ε] => be*len-Expr.sqrt bd+ε;
    yieldTensors [cm,bm,cg,bg]

/-- For p=2 or 3, bound each shell by its larger endpoint. The exterior
integral is 4π b^p R³/(2p-3), using Euclidean volume in dimension three. -/
def mass (m p : Nat) (knots b : Slot Γ (Vec (m+2))) : Step Γ R0 :=
  ∑ᵀ over [knots[i] as r,knots[j] as s,b[i] as a,b[j] as c] =>
    4*Expr.pi*(δ[j, i+1] * (s^3-r^3) * (maxR a c)^p / 3 +
      δ[i, .integer (m+1)]*δ[j, i] * r^3*a^p/Expr.toReal (.integer (2*p-3)))

def meshChecks (s : Layout) : Region (Data s) (Tests s) :=
  ⟨[[],[],[s.shells+1],[n s],[n s],[k s],[k s],[],[]],tensorMap [w,ε,_z,_σ,_y,_h] =>
    letTensor step : R0 := readAt w (offStep s);
    letTensor knots : Vec (n s) := slice w (offKnot s);
    letTensor first : R0 := ∑ᵀ over [knots[i] as v,ε] => δ[i, 0]*(ε-|v|);
    letTensor gaps : Vec (s.shells+1) := ∑ᵀ (i) over [knots[j] as v] =>
      (δ[j, i+1]-δ[j, i])*v;
    letTensor cb : Vec (n s) := slice w (offCentre s);
    letTensor bb : Vec (n s) := slice w (offBox s);
    letTensor cn : Vec (n s) := ∑ᵀ (i) over [cb[i] as v,ε] => v+ε;
    letTensor bn : Vec (n s) := ∑ᵀ (i) over [bb[i] as v,ε] => v+ε;
    letTensor a : Flags (k s) := flags s;
    letTensor radii : Vec (k s) := slice w (offRadius s);
    letTensor scales : Vec (k s) := slice w (offScale s);
    letTensor rn : Vec (k s) := ∑ᵀ (i) over [a[i] as flag,radii[i] as v,ε] =>
      Expr.toReal flag*v+ε;
    letTensor sn : Vec (k s) := ∑ᵀ (i) over [scales[i] as v] => v^2;
    letTensor ci : R0 := mass s.shells 2 knots cb;
    letTensor bi : R0 := mass s.shells 3 knots bb;
    letTensor cg : R0 := readAt w ScalarField.centreGrad.column;
    letTensor bg : R0 := readAt w ScalarField.boxGrad.column;
    letTensor cm : R0 := ∑ᵀ over [ci,cg,ε] => cg^2-ci+ε;
    letTensor bm : R0 := ∑ᵀ over [bi,bg,ε] => bg^3-bi+ε;
    yieldTensors [step,first,gaps,cn,bn,rn,sn,cm,bm]⟩

def blockArgs (s : Layout) (offset width : Nat) : TensorMap (Args s) [Vec width,R0] :=
  tensorMap [w,ε,_z,_σ,_y,_h] =>
    letTensor data : Vec width := slice w offset;
    yieldTensors [data,ε]

def block (s : Layout) (offset : Nat) (c : Certificate (Vec width) [R0]) :
    Region (Data s) (Tests s) :=
  ⟨c.conclusion.shapes,pipeMaps (blockArgs s offset width) c.conclusion.residuals⟩

def framePlanes (s : Layout) (w : Slot Γ (Data s)) : Step Γ (Frame.Data (k s)) :=
  ∑ᵀ (p,i,j) over [w[h]] =>
    δ[h, .integer (offFrame s) + (p * .integer (k s) + i) * .integer (k s) + j] * w

abbrev FrameInputs (s : Layout) := [Frame.Data (k s),Flags (k s),R0,Vec (k s),R0]

def frameArgs (s : Layout) : TensorMap (Args s) (FrameInputs s) :=
  tensorMap [w, ε, x, _σ, _y, _h] =>
    letTensor planes : Frame.Data (k s) := framePlanes s w;
    letTensor adj : Flags (k s) := flags s;
    letTensor bound : R0 := readAt w ScalarField.stiffNorm.column;
    yieldTensors [planes,adj,bound,x,ε]

def inverseArgs (s : Layout) : TensorMap (FrameInputs s) [Frame.Data (k s),R0] :=
  tensorMap [planes,_adj,_bound,_x,ε] => yieldTensors [planes,ε]

def normArgs (s : Layout) : TensorMap (FrameInputs s) [Flags (k s),Mat (k s) (k s),R0,Vec (k s),R0] :=
  tensorMap [planes,adj,bound,x,ε] =>
    letTensor frame : Mat (k s) (k s) := Frame.plane planes 0;
    yieldTensors [adj,frame,bound,x,ε]

/-- The same pair of planes feeds the inverse residual and the stiff norm.
The free vector ranges over all of ℝᵏ, before parameter projection. -/
def frameChecks (s : Layout) : Region (Data s) (Tests s) :=
  ⟨[[],[]], pipeMaps (frameArgs s) (pairMaps
    (pipeMaps (inverseArgs s) (Frame.certificate (k s)).conclusion.residuals)
    (pipeMaps (normArgs s) (Parameters.stiffNorm (k s))))⟩

def pointwiseChecks (s : Layout) : Region (Data s) (Tests s) :=
  ⟨[[],[],[],[]],pipeMaps (evaluated s) (pipeMaps (prepareMargins s) pointwiseMargins)⟩

/-- One witness for the shift estimates and the scalar tests that consume
them. Test inputs are positive slack, an unrestricted parameter seed, time,
base point and displacement seed. The reference is an encoded zero-parameter
field whose identification with D.given belongs to the global decoder. -/
def certificate (s : Layout) : Certificate (Data s) (Tests s) where
  premise := ⟨[[]],tensorMap [_w,ε,_z,_σ,_y,_h] => yieldTensors [ε]⟩
  conclusion :=
    Region.inter (block s 0 scalarCertificate)
      (Region.inter (block s scalarWidth (ProfileField.affineCertificate s.chart s.centre s.tangents s.arity))
        (Region.inter (block s (offRef s) (ProfileField.certificate (refC s) s.refMembers))
          (Region.inter (frameChecks s) (Region.inter (meshChecks s) (pointwiseChecks s)))))

end AlpogeBuckmaster.Translation.ShiftEnclosure
