import Certificate.RowFamily

namespace AlpogeBuckmaster.Translation.RealRowGramProgram
open NumericalCertificates RealNode ComplexNode RowFamily

abbrev rows (s : Layout n) := Fintype.card (RowIndex s)
abbrev Result (s : Layout n) := Mat (rows s) (rows s)

def realPair (p q : Bool) (z : Expr V .complex) : Expr V .real :=
  if p = q then z.re else if p then z.im else -z.im

def embedPart (s : Layout n) (k : BlockId s) (p q : Fin (block s k).parts) :
    TensorMap [CMat (block s k).tests (block s k).tests] [Result s] :=
  tensorMap [G] =>
    letTensor out : Result s := ∑ᵀ (x,y) over [G[i,j] as z] =>
      let start : Expr _ .int := .integer (rowStart s k)
      let parts : Expr _ .int := .integer (block s k).parts
      let r := start + parts * i + .integer p.val
      let c := start + parts * j + .integer q.val
      let weight := if (block s k).label = 0 then 4 * Expr.pi else 2 * Expr.pi
      δ[x,r] * δ[y,c] * (weight * realPair (p.val == 0) (q.val == 0) z);
    yieldTensors [out]

def addResult (s : Layout n) : TensorMap [Result s, Result s] [Result s] :=
  tensorMap [a,b] =>
    letTensor out : Result s := ∑ᵀ (i,j) over [a[i,j] as x,b[i,j] as y] => x+y;
    yieldTensors [out]

def sumResults (s : Layout n) (xs : List (TensorMap Γ [Result s])) : TensorMap Γ [Result s] :=
  xs.foldr (fun a b => (a.pairMaps b).pipeMaps (addResult s))
    (.bind (t := Result s) (∑ᵀ (i,j) over [] => 0) (.ret (.cons .here .nil)))

def gramInput (s : Layout n) (k : BlockId s) :
    TensorMap [Data s] [CellRows.Coeff (block s k).tests (block s k).degree, R0, R0, R0, R0] :=
  tensorMap [w] =>
    letTensor a : CellRows.Coeff (block s k).tests (block s k).degree :=
      CellRows.coefficientsAt (block s k).tests (block s k).degree (blockOffset s k+1) w;
    letTensor rLo : R0 := CellRows.endpoint w (CellMesh.wall (block s k).cell 0);
    letTensor rHi : R0 := CellRows.endpoint w (CellMesh.wall (block s k).cell 1);
    letTensor zLo : R0 := CellRows.endpoint w (CellMesh.wall (block s k).cell 2);
    letTensor zHi : R0 := CellRows.endpoint w (CellMesh.wall (block s k).cell 3);
    yieldTensors [a,rLo,rHi,zLo,zHi]

def complexBlock (s : Layout n) (k : BlockId s) :=
  (gramInput s k).pipeMaps
    (CellPolynomials.testBlockMatrix (block s k).tests (block s k).degree (block s k).degree)

def realBlock (s : Layout n) (k : BlockId s) :
    TensorMap [Data s] [Result s] :=
  (complexBlock s k).pipeMaps (sumResults s <|
    List.ofFn fun p => sumResults s (List.ofFn fun q => embedPart s k p q))

/-- The real generator Gram reuses each complex test-block contraction once.
Each real/imaginary part is embedded into the shared canonical row order. -/
def gram (s : Layout n) : TensorMap [Data s] [Result s] :=
  sumResults s (List.ofFn (realBlock s))

end AlpogeBuckmaster.Translation.RealRowGramProgram
