import Translation.OrbitEvaluationTensor
import Certificate.ComplexNode

namespace AlpogeBuckmaster.Translation.FourierReference

open NumericalCertificates RealNode ComplexNode Breakdown.CertCell Breakdown.CertCell.GivenShape ProfileField

abbrev Args (c : Chart) (n : ℕ) := [Vec n, Vec c.parameters, R0, Vec 3]

private def addVectors : TensorMap [CVec p, CVec p] [CVec p] :=
  tensorMap [a,b] =>
    letTensor out : CVec p := ∑ᵀ (i) over [a[i] as u,b[i] as v] => u + v;
    yieldTensors [out]

private def sumMaps : List (TensorMap T [CVec p]) → TensorMap T [CVec p]
  | [] => .bind (t := CVec p) (∑ᵀ (i) over [] => 0) (.ret (.cons .here .nil))
  | a :: rest => (a.pairMaps (sumMaps rest)).pipeMaps addVectors

private def conjugate : TensorMap [CVec p] [CVec p] :=
  tensorMap [a] =>
    letTensor out : CVec p := ∑ᵀ (i) over [a[i] as z] => Expr.pair z.re (-z.im);
    yieldTensors [out]

private def flipOutput : TensorMap [ProfileKey.C3] [ProfileKey.C3] :=
  tensorMap [a] =>
    letTensor out : ProfileKey.C3 := ∑ᵀ (i) over [a[i] as z] => Expr.toComplex (2*δ[i, 0]-1) * z;
    yieldTensors [out]

private def flipInput (c : Chart) (r : Member) :
    TensorMap [r.localData c, Vec c.parameters, R0, Vec 3] [r.localData c, Vec c.parameters, R0, Vec 3] :=
  tensorMap [w,q,σ,y] =>
    letTensor out : Vec 3 := ∑ᵀ (i) over [y[i] as z] => (2*δ[i, 0]-1)*z;
    yieldTensors [w,q,σ,out]

/-- One complex representative evaluator per block of a packed field. -/
abbrev Representative (c : Chart) (p : ℕ) :=
  (r : Member) → TensorMap [r.localData c, Vec c.parameters, R0, Vec 3] [CVec p]

private def keyValue (c : Chart) (raw : Representative c p) (reflect : TensorMap [CVec p] [CVec p])
    (r : Member) (k : FieldKey) :
    TensorMap [r.localData c, Vec c.parameters, R0, Vec 3] [CVec p] :=
  let v := raw r
  let f := ((flipInput c r).pipeMaps v).pipeMaps reflect
  if k = r.paperKey then v
  else if k = r.paperKey.negKey then v.pipeMaps conjugate
  else if k = r.paperKey.flipKey then f
  else f.pipeMaps conjugate

private def selectedKeys (r : Member) (select : FieldKey → Bool) : List FieldKey :=
  [r.paperKey, r.paperKey.negKey, r.paperKey.flipKey, r.paperKey.flipKey.negKey].dedup.filter select

private def memberMode (c : Chart) (r : Member) (offset : ℕ) (select : FieldKey → Bool)
    (raw : Representative c p) (reflect : TensorMap [CVec p] [CVec p]) :
    TensorMap (Args c n) [CVec p] :=
  let project : TensorMap (Args c n) [r.localData c, Vec c.parameters, R0, Vec 3] :=
    tensorMap [w,q,σ,y] =>
      letTensor block : r.localData c := gather c r offset w;
      yieldTensors [block,q,σ,y]
  project.pipeMaps (sumMaps ((selectedKeys r select).map (keyValue c raw reflect r)))

private def memberMaps (c : Chart) (n : ℕ) (select : FieldKey → Bool) (raw : Representative c p)
    (reflect : TensorMap [CVec p] [CVec p]) (offset : ℕ) :
    List Member → List (TensorMap (Args c n) [CVec p])
  | [] => []
  | r :: rs => memberMode c r offset select raw reflect :: memberMaps c n select raw reflect (offset + r.width) rs

def orbitMap (c : Chart) (rs : List Member) (select : FieldKey → Bool) (raw : Representative c p)
    (reflect : TensorMap [CVec p] [CVec p]) : TensorMap [Data c rs, Vec c.parameters, R0, Vec 3] [CVec p] :=
  sumMaps (memberMaps c _ select raw reflect (common c) rs)

/-- Route a physical harmonic to the distinct keys of its representative
orbits. Every output component uses the same key filter. -/
def orbitModeMap (c : Chart) (rs : List Member) (ξ : ℤ × ℤ) (raw : Representative c p)
    (reflect : TensorMap [CVec p] [CVec p]) : TensorMap [Data c rs, Vec c.parameters, R0, Vec 3] [CVec p] :=
  orbitMap c rs (fun k => decide (labelHarmonic ProfileKey.azimuthOrder k.label = ξ)) raw reflect

/-- Sum every distinct key once, for the physical field or its derivatives. -/
def orbitAllMap (c : Chart) (rs : List Member) (raw : Representative c p)
    (reflect : TensorMap [CVec p] [CVec p]) : TensorMap [Data c rs, Vec c.parameters, R0, Vec 3] [CVec p] :=
  orbitMap c rs (fun _ => true) raw reflect

/-- The complex velocity coefficient for a static physical harmonic. -/
def velocityMap (c : Chart) (rs : List Member) (ξ : ℤ × ℤ) :
    TensorMap [Data c rs, Vec c.parameters, R0, Vec 3] [ProfileKey.C3] :=
  orbitModeMap c rs ξ (representativeValue c) flipOutput

end AlpogeBuckmaster.Translation.FourierReference
