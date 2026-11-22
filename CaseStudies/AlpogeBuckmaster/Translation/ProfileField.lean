import Translation.ProfileKey

namespace AlpogeBuckmaster.Translation.ProfileField
open NumericalCertificates RealNode ProfileKey

structure Chart where
  stepCells : Nat
  stepDegree : Nat
  parameters : Nat
  originDegree : Nat
  wholeOrigin : Bool

private def layout (c : Chart) (g : MeshLayout) : Layout :=
  ⟨g,c.stepCells,c.stepDegree,c.parameters⟩

inductive Member where
  | nonaxis (g : MeshLayout) (key : Key) (hm : key.azimuth ≠ 0)
      (hr : 2 ≤ g.radialT.order) (hp : 2 ≤ g.polarX.order)
  | axis (g : MeshLayout) (high : Nat) (time phase : Int)
      (ht : 2 ≤ g.radialT.order) (hx : 2 ≤ g.radialX.order)

private def Member.grid : Member → MeshLayout
  | .nonaxis g .. | .axis g .. => g

private def Member.label : Member → Int × Int × Int
  | .nonaxis _ k .. => (k.azimuth,k.timeLabel,k.phaseIndex)
  | .axis _ _ l j .. => (0,l,j)

private def orbit (z : Int × Int × Int) :=
  let (a,b,j) := z
  [(a,b,j),(-a,-b,-j),(-a,b-a,j),(a,a-b,-j)]

private def Member.width (r : Member) :=
  let g := r.grid
  (JetSpline.Data g.radialT g.radialX).shape.head! +
    (JetSpline.Data g.polarT g.polarX).shape.head! + (match r with | .axis .. => 2 | _ => 0)

private def header (c : Chart) :=
  (StepPhase.Data c.stepCells c.stepDegree).shape.head! + 2 + c.parameters

private def common (c : Chart) := header c + (c.originDegree+2)

/-- The step, chart, base phase, rates and origin polynomial occur once.
Each representative contributes two jet blocks and, in the axisymmetric
case, one complex axis coefficient. -/
abbrev Data (c : Chart) (rs : List Member) := Vec (common c + (rs.map Member.width).sum)

private def Member.localData (c : Chart) (r : Member) :=
  match r with
  | .nonaxis g .. => ProfileKey.Data (layout c g)
  | .axis g .. => AxisData (layout c g) c.originDegree

/-- For an output coordinate i in [0,N), cut≤N, this is 1 iff i<cut. -/
private def before (i : Expr V .int) (cut N : Nat) : Expr V .int :=
  Expr.delta ((i + .integer N - .integer cut) / .integer N)

theorem before_eval {V : Kind → Type} (env : ∀ {k}, V k → Scalar k) (idx : Expr V .int)
    {cut size : Nat} (hc : cut ≤ size) (h0 : 0 ≤ idx.eval env) (hi : idx.eval env < (size : ℤ)) :
    (before idx cut size).eval env = (if idx.eval env < (cut : ℤ) then 1 else 0) := by
  let i : ℤ := idx.eval env
  change (if (i + (size : ℤ) - (cut : ℤ)) / (size : ℤ) = 0 then (1 : ℤ) else 0) =
    (if i < cut then 1 else 0)
  change (0 : ℤ) ≤ i at h0
  change i < (size : ℤ) at hi
  have hs : 0 < (size : ℤ) := lt_of_le_of_lt h0 hi
  have hcut : (cut : ℤ) ≤ (size : ℤ) := by exact_mod_cast hc
  have hn : 0 ≤ i + size - cut := by omega
  have test : (i + size - cut) / (size : ℤ) = 0 ↔ i < cut := by
    constructor
    · intro h
      have lt : (i + size - cut) / (size : ℤ) < 1 := by omega
      have := (Int.ediv_lt_iff_lt_mul hs).mp lt
      omega
    · intro h
      exact Int.ediv_eq_zero_of_lt hn (by omega)
  simp only [test]

private def gatherAt (c : Chart) (n stop offset : Nat) (w : Slot Γ (Vec total)) :
    Step Γ (Vec n) :=
  ∑ᵀ (i) over [w[j] as z] =>
    let h := before i (header c) n
    let body := before i stop n
    let shift := (body-h)*(.integer offset - .integer (header c)) +
      (1-body)*(.integer (header c) - .integer stop)
    kronecker j (i+shift) * z

private def gather (c : Chart) (r : Member) (offset : Nat) (w : Slot Γ (Vec total)) :
    Step Γ (r.localData c) :=
  match r with
  | .nonaxis g .. =>
    let n := (ProfileKey.Data (layout c g)).shape.head!
    gatherAt c n n offset w
  | .axis g .. =>
    let n := (AxisData (layout c g) c.originDegree).shape.head!
    gatherAt c n (n-(c.originDegree+2)) offset w

private abbrev Args (c : Chart) (n : Nat) := [Vec n,Vec c.parameters,R0,Vec 3]

private def localValue (c : Chart) (r : Member) :
    TensorMap [r.localData c,Vec c.parameters,R0,Vec 3] [Vec 3] :=
  match r with
  | .nonaxis g k hm hr hp => nonaxisOrbit (layout c g) k hm hr hp
  | .axis g h l j ht hx => axisOrbit (layout c g) c.originDegree h l j c.wholeOrigin ht hx

private def one (c : Chart) (r : Member) (offset : Nat) : TensorMap (Args c n) [Vec 3] :=
  let project : TensorMap (Args c n) [r.localData c,Vec c.parameters,R0,Vec 3] :=
    tensorMap [w,q,σ,y] =>
      letTensor block : r.localData c := gather c r offset w;
      yieldTensors [block,q,σ,y]
  pipeMaps project (localValue c r)

private def sumFrom (c : Chart) (n offset : Nat) : List Member → TensorMap (Args c n) [Vec 3]
  | [] => tensorMap [_w,_q,_σ,_y] =>
      letTensor out : Vec 3 := ∑ᵀ (i) over [] => 0;
      yieldTensors [out]
  | r :: rs =>
    pipeMaps (pairMaps (one c r offset) (sumFrom c n (offset+r.width) rs)) (tensorMap [a,b] =>
      letTensor out : Vec 3 := ∑ᵀ (i) over [a[i] as u,b[i] as v] => u+v;
      yieldTensors [out])

def evaluate (c : Chart) (rs : List Member) :
    TensorMap [Data c rs,Vec c.parameters,R0,Vec 3] [Vec 3] :=
  sumFrom c _ (common c) rs

private def rules (c : Chart) (r : Member) : Certificate (r.localData c) [R0] :=
  match r with
  | .nonaxis g k hm hr hp => nonaxisCertificate (layout c g) k hm hr hp
  | .axis g _ l j ht hx => axisCertificate (layout c g) c.originDegree l j c.wholeOrigin ht hx

private def allFrom (c : Chart) (n offset : Nat) : List Member → Region (Vec n) [R0]
  | [] => ⟨[],tensorMap [_w,_ε] => yieldTensors []⟩
  | r :: rs =>
    let head := (rules c r).conclusion
    let tail := allFrom c n (offset+r.width) rs
    let project : TensorMap [Vec n,R0] [r.localData c,R0] := tensorMap [w,ε] =>
      letTensor block : r.localData c := gather c r offset w;
      yieldTensors [block,ε]
    ⟨head.shapes ++ tail.shapes, by
      simpa only [List.map_append] using pairMaps (pipeMaps project head.residuals) tail.residuals⟩

/-- Reject repeated symmetry orbits by inspecting static labels. Even an empty
field has to carry valid chart, phase and origin data. -/
def certificate (c : Chart) (rs : List Member) : Certificate (Data c rs) [R0] where
  premise := ⟨[[]],tensorMap [_w,ε] => yieldTensors [ε]⟩
  conclusion :=
    let disjoint := rs.Pairwise (fun a b => a.label ∉ orbit b.label)
    let headerMap : TensorMap [Data c rs,R0] [R0,R0,R0,R0] := tensorMap [w,ε] =>
      letTensor orbits : R0 := ∑ᵀ () over [] => if disjoint then 1 else 0;
      letTensor den : R0 := ∑ᵀ () over [w[j] as z] =>
        kronecker j (.integer ((StepPhase.Data c.stepCells c.stepDegree).shape.head!+1))*z;
      letTensor edge : R0 := ∑ᵀ () over [w[j] as z] => kronecker j (.integer (header c))*z;
      letTensor upper : R0 := ∑ᵀ () over [edge[] as e,ε[] as slack] =>
        if c.wholeOrigin then slack-Expr.sqrt ((1-e)^2) else slack+1-e;
      yieldTensors [orbits,den,edge,upper]
    let step := (StepPhase.certificate c.stepCells c.stepDegree).conclusion
    let project : TensorMap [Data c rs,R0] [StepPhase.Data c.stepCells c.stepDegree,R0] :=
      tensorMap [w,ε] =>
        letTensor data : StepPhase.Data c.stepCells c.stepDegree := ∑ᵀ (i) over [w[i] as z] => z;
        yieldTensors [data,ε]
    let fields := allFrom c _ (common c) rs
    ⟨[[],[],[],[]] ++ (step.shapes ++ fields.shapes), by
      simpa only [List.map_append,List.map_cons,List.map_nil] using
        pairMaps headerMap (pairMaps (pipeMaps project step.residuals) fields.residuals)⟩


/-- The centre and each tangent may use different origin data and keys. -/
structure FieldSpec where
  degree : Nat
  whole : Bool
  members : List Member

private def FieldSpec.chart (f : FieldSpec) (c : Chart) : Chart :=
  {c with originDegree := f.degree, wholeOrigin := f.whole}

private def FieldSpec.payload (f : FieldSpec) :=
  (f.degree+2) + (f.members.map Member.width).sum

private def familyWidth (c : Chart) (centre : FieldSpec) (tangent : List FieldSpec) :=
  header c + centre.payload + (tangent.map FieldSpec.payload).sum

abbrev FamilyData (c : Chart) (centre : FieldSpec) (tangent : List FieldSpec) :=
  Vec (familyWidth c centre tangent)

private def extract (c : Chart) (f : FieldSpec) (offset : Nat) (w : Slot Γ (Vec n)) :
    Step Γ (Data (f.chart c) f.members) :=
  let size := header c + f.payload
  ∑ᵀ (i) over [w[j] as z] =>
    kronecker j (i+(1-before i (header c) size)*(.integer offset - .integer (header c))) * z

private def fieldMap (c : Chart) (f : FieldSpec) (offset : Nat) : TensorMap (Args c n) [Vec 3] :=
  let project : TensorMap (Args c n) [Data (f.chart c) f.members,Vec c.parameters,R0,Vec 3] :=
    tensorMap [w,q,σ,y] =>
      letTensor block : Data (f.chart c) f.members := extract c f offset w;
      yieldTensors [block,q,σ,y]
  pipeMaps project (evaluate (f.chart c) f.members)

private def tangentSum (c : Chart) (n i offset : Nat) : List FieldSpec → TensorMap (Args c n) [Vec 3]
  | [] => tensorMap [_w,_q,_σ,_y] =>
      letTensor out : Vec 3 := ∑ᵀ (j) over [] => 0;
      yieldTensors [out]
  | f :: fs =>
    let coord : TensorMap (Args c n) [R0] := tensorMap [_w,q,_σ,_y] =>
      letTensor u : R0 := ∑ᵀ () over [q[j] as v] => kronecker j (.integer i)*v;
      yieldTensors [u]
    let head := pairMaps coord (fieldMap c f offset)
    pipeMaps (pairMaps head (tangentSum c n (i+1) (offset+f.payload) fs))
      (tensorMap [q,a,b] =>
        letTensor out : Vec 3 := ∑ᵀ (j) over [q[] as u,a[j] as v,b[j] as z] => u*v+z;
        yieldTensors [out])

/-- The complete centre-plus-tangents field for this finite profile encoding.
The same q enters every key phase and weights the tangent sum. -/
def affine (c : Chart) (centre : FieldSpec) (tangent : List FieldSpec) (_k : tangent.length = c.parameters) :
    TensorMap [FamilyData c centre tangent,Vec c.parameters,R0,Vec 3] [Vec 3] :=
  pipeMaps (pairMaps (fieldMap c centre (header c))
      (tangentSum c _ 0 (header c+centre.payload) tangent))
    (tensorMap [a,b] =>
      letTensor out : Vec 3 := ∑ᵀ (j) over [a[j] as u,b[j] as v] => u+v;
      yieldTensors [out])

private def familyChecks (c : Chart) (n offset : Nat) : List FieldSpec → Region (Vec n) [R0]
  | [] => ⟨[],tensorMap [_w,_ε] => yieldTensors []⟩
  | f :: fs =>
    let checks := (certificate (f.chart c) f.members).conclusion
    let tail := familyChecks c n (offset+f.payload) fs
    let project : TensorMap [Vec n,R0] [Data (f.chart c) f.members,R0] := tensorMap [w,ε] =>
      letTensor block : Data (f.chart c) f.members := extract c f offset w;
      yieldTensors [block,ε]
    ⟨checks.shapes ++ tail.shapes, by
      simpa only [List.map_append] using pairMaps (pipeMaps project checks.residuals) tail.residuals⟩

def affineCertificate (c : Chart) (centre : FieldSpec) (tangent : List FieldSpec)
    (_k : tangent.length = c.parameters) : Certificate (FamilyData c centre tangent) [R0] where
  premise := ⟨[[]],tensorMap [_w,ε] => yieldTensors [ε]⟩
  conclusion := familyChecks c _ (header c) (centre :: tangent)

end AlpogeBuckmaster.Translation.ProfileField
