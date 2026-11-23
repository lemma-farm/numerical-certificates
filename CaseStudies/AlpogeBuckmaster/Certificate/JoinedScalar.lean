import Certificate.PlaneJoins

namespace AlpogeBuckmaster.Translation.JoinedScalar
open NumericalCertificates RealNode Splines

abbrev Test (nt nu nl dt du dl : ℕ) :=
  [Vec (nu+1), Vec (nl+1), Coeffs nt nu dt du, Coeffs nt nl dt dl, R0]

abbrev Check (nt nu nl dt du dl : ℕ) := Region (Vec (nt+1)) (Test nt nu nl dt du dl)

def axisCheck (source : TensorMap (P :: T) [Vec (n+1), R0]) : Region P T :=
  ⟨[[n],[],[]], source.pipeMaps (meshAxis n)⟩

def interiorCheck (source : TensorMap (P :: T) [Coeffs nt nx dt dx, Vec (nt+1), Vec (nx+1), R0])
    (o : ℕ) : Region P T :=
  ⟨[[nt-1,nx,dx+1],[nt,nx-1,dt+1]], source.pipeMaps
    ((joins nt nx dt dx o false).pipeMaps (tensorMap [radial, transverse, _parity] =>
      yieldTensors [radial, transverse]))⟩

def radial (nt nu nl dt du dl : ℕ) : Check nt nu nl dt du dl :=
  axisCheck (tensorMap [t,_xu,_xl,_upper,_lower,ε] => yieldTensors [t,ε])

def upperMesh (nt nu nl dt du dl : ℕ) : Check nt nu nl dt du dl :=
  axisCheck (tensorMap [_t,xu,_xl,_upper,_lower,ε] => yieldTensors [xu,ε])

def lowerMesh (nt nu nl dt du dl : ℕ) : Check nt nu nl dt du dl :=
  axisCheck (tensorMap [_t,_xu,xl,_upper,_lower,ε] => yieldTensors [xl,ε])

def upperJoins (nt nu nl dt du dl o : ℕ) : Check nt nu nl dt du dl :=
  interiorCheck (tensorMap [t,xu,_xl,upper,_lower,ε] => yieldTensors [upper,t,xu,ε]) o

def lowerJoins (nt nu nl dt du dl o : ℕ) : Check nt nu nl dt du dl :=
  interiorCheck (tensorMap [t,_xu,xl,_upper,lower,ε] => yieldTensors [lower,t,xl,ε]) o

def plane (nt nu nl dt du dl a : ℕ) : Check nt nu nl dt du dl :=
  let source : TensorMap (Vec (nt+1) :: Test nt nu nl dt du dl)
      [Coeffs nt nu dt du, Coeffs nt nl dt dl, R0] :=
    tensorMap [_t,_xu,_xl,upper,lower,ε] => yieldTensors [upper,lower,ε]
  ⟨[[nt,dt+1,a+1]], source.pipeMaps (PlaneJoins.residuals nt nu nl dt du dl a)⟩

def checks (nt nu nl dt du dl a : ℕ) : List (Check nt nu nl dt du dl) :=
  [radial nt nu nl dt du dl, upperMesh nt nu nl dt du dl, lowerMesh nt nu nl dt du dl,
    plane nt nu nl dt du dl a] ++
  (List.range (a+1)).map (upperJoins nt nu nl dt du dl) ++
  (List.range (a+1)).map (lowerJoins nt nu nl dt du dl)

/-- Check the three mesh axes, both sets of interior joins and the central
plane against the same tables. -/
def region (nt nu nl dt du dl a : ℕ) : Check nt nu nl dt du dl :=
  (checks nt nu nl dt du dl a).foldr Region.inter ⟨[], .ret .nil⟩

abbrev Packed (nt nu nl dt du dl : ℕ) : TensorTy :=
  ⟨.complex, [(nt+1) + (nu+1) + (nl+1) + nt*nu*(dt+1)*(du+1) + nt*nl*(dt+1)*(dl+1)]⟩

def knots (w : Slot Γ ⟨.complex,[width]⟩) (offset n : ℕ) : Step Γ (Vec (n+1)) :=
  ∑ᵀ (i) over [w[h] as z] => δ[h, .integer offset + i] * z.re

def coefficients (w : Slot Γ ⟨.complex,[width]⟩) (offset nt nx dt dx : ℕ) :
    Step Γ (Coeffs nt nx dt dx) :=
  ∑ᵀ (i,j,p,q) over [w[h] as z] =>
    δ[h, .integer offset + (((i * .integer nx + j) * .integer (dt+1) + p) * .integer (dx+1) + q)] * z

/-- The three real knot vectors occupy the prefix, followed by the two
complex coefficient tables in cell-major order. -/
def unpack (nt nu nl dt du dl : ℕ) :
    TensorMap [Packed nt nu nl dt du dl, R0] (Vec (nt+1) :: Test nt nu nl dt du dl) :=
  let offset := (nt+1) + (nu+1) + (nl+1)
  tensorMap [w, ε] =>
    letTensor t : Vec (nt+1) := knots w 0 nt;
    letTensor xu : Vec (nu+1) := knots w (nt+1) nu;
    letTensor xl : Vec (nl+1) := knots w ((nt+1)+(nu+1)) nl;
    letTensor u : Coeffs nt nu dt du := coefficients w offset nt nu dt du;
    letTensor l : Coeffs nt nl dt dl := coefficients w (offset + nt*nu*(dt+1)*(du+1)) nt nl dt dl;
    yieldTensors [t,xu,xl,u,l,ε]

/-- One packed witness and one universally positive slack suffice for all
the joined scalar conditions at derivative orders through `a`. -/
def certificate (nt nu nl dt du dl a : ℕ) : Certificate (Packed nt nu nl dt du dl) [R0] where
  premise := ⟨[[]], tensorMap [_w,ε] => yieldTensors [ε]⟩
  conclusion := ⟨(region nt nu nl dt du dl a).shapes,
    (unpack nt nu nl dt du dl).pipeMaps (region nt nu nl dt du dl a).residuals⟩

end AlpogeBuckmaster.Translation.JoinedScalar
