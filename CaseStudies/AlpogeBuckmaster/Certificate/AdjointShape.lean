import Certificate.ProfileField

namespace AlpogeBuckmaster.Translation.AdjointShape
open NumericalCertificates RealNode ProfileField

/-- All adjoints use one chart, phase, and origin. Each field has its own
representative keys, with a static selection of the active adjoints. -/
structure Layout (k : ℕ) where
  chart : Chart
  active : Fin k → Bool
  members : Fin k → List Member

def Layout.width (s : Layout k) (i : Fin k) : ℕ := (s.members i |>.map Member.width).sum

def Layout.offset (s : Layout k) (i : Fin k) : ℕ :=
  common s.chart + ((List.ofFn s.width).take i.val).sum

abbrev Data (s : Layout k) := Vec (common s.chart + (List.ofFn s.width).sum)

/-- Read the chart and origin prefix, followed by the selected field's jet
payload. The same prefix also represents the empty field. -/
def fieldView (c : Chart) (rs : List Member) (offset : ℕ) (w : Slot Γ (Vec n)) :
    Step Γ (ProfileField.Data c rs) :=
  let size := (ProfileField.Data c rs).shape.head!
  ∑ᵀ (i) over [w[j] as z] =>
    δ[j, i + (1-before i (common c) size) * (.integer offset - .integer (common c))] * z

def fieldCheck (c : Chart) (rs : List Member) (offset : ℕ) (n : ℕ) : Region (Vec n) [R0] :=
  let args : TensorMap [Vec n,R0] [ProfileField.Data c rs,R0] := tensorMap [w,ε] =>
    letTensor field : ProfileField.Data c rs := fieldView c rs offset w;
    yieldTensors [field,ε]
  let target := (ProfileField.certificate c rs).conclusion
  ⟨target.shapes,args.pipeMaps target.residuals⟩

/-- The paper's high order is the power of the outer radial weight. -/
def highOrder : Member → ℕ
  | .nonaxis _ key .. => key.extraHigh+1
  | .axis _ high .. => high+1

def orderCheck (s : Layout k) : Region (Data s) [R0] :=
  ⟨[[]],tensorMap [_w,_ε] =>
    letTensor orders : R0 := ∑ᵀ over [] =>
      if ∀ i, s.active i = true → (s.members i).all (fun r => decide (3 ≤ highOrder r)) = true
      then 1 else 0;
    yieldTensors [orders]⟩

/-- Check the common chart even if there are no active adjoints. Check the
jet data, disjoint representative orbits, and decay orders of every active field. -/
def certificate (s : Layout k) : Certificate (Data s) [R0] where
  premise := ⟨[[]],tensorMap [_w,ε] => yieldTensors [ε]⟩
  conclusion := (orderCheck s).inter <|
    ((List.finRange k).filter s.active).foldr
      (fun i rest => (fieldCheck s.chart (s.members i) (s.offset i) _).inter rest)
      (fieldCheck s.chart [] (common s.chart) _)

end AlpogeBuckmaster.Translation.AdjointShape
