import Certificate.CellBoxReplayDomain
import Certificate.ShiftEnclosure

namespace AlpogeBuckmaster.Translation.CellBoxReplay

open NumericalCertificates RealNode

abbrev Resolved (mesh : CellMesh.Layout n) (K : Fin n) := (mesh.cells K).resolved
abbrev Tested (mesh : CellMesh.Layout n) (K : Fin n) := (mesh.cells K).tested

/-- All maps read the same packed candidate as the mesh and leaf checks. -/
structure Layout (P : TensorTy) (mesh : CellMesh.Layout n) where
  walls : TensorMap [P] [CellMesh.Data n]
  constants : Fin n → TensorMap [P] [Vec 4]
  rowWeight : ∀ K, Tested mesh K → TensorMap [P] [R0]
  errors : Fin n → TensorMap [P] [Vec 5]
  length : ∀ K, Resolved mesh K → TensorMap [P,R0,R0] [R0]

abbrev PenaltyMaps (P : TensorTy) (mesh : CellMesh.Layout n) :=
  ∀ K, Resolved mesh K → TensorMap [P] [Vec 6]

def keyList (s : Finset CellMesh.Key) : List CellMesh.Key :=
  Finset.sort (α := ℤ ×ₗ ℤ) s (· ≤ ·)

def labelList (s : Finset CellMesh.Key) : List s :=
  (keyList s).attach.map fun i =>
    ⟨i.val, (Finset.mem_sort (α := ℤ ×ₗ ℤ) (· ≤ ·)).1 i.property⟩

variable {n : ℕ} {mesh : CellMesh.Layout n} {P : TensorTy}

def Layout.rowMap (s : Layout P mesh) (K : Fin n) (ι : CellMesh.Key) : TensorMap [P] [R0] :=
  if h : ι ∈ (mesh.cells K).tested then s.rowWeight K ⟨ι,h⟩
  else tensorMap [_w] =>
    letTensor z : R0 := ∑ᵀ over [] => 0;
    yieldTensors [z]

def static (m : TensorMap [P] out) : TensorMap (P :: Inputs) out :=
  let parent : TensorMap (P :: Inputs) [P] := tensorMap [w,_ε,_r,_z] => yieldTensors [w]
  parent.pipeMaps m

def slack : TensorMap (P :: Inputs) [R0] :=
  tensorMap [_w,ε,_r,_z] => yieldTensors [ε]

def constantSigns : TensorMap [Vec 4,R0] [R0,R0,R0,R0] :=
  tensorMap [d,ε] =>
    letTensor src : R0 := ShiftEnclosure.readAt d 0;
    letTensor len : R0 := ShiftEnclosure.readAt d 1;
    letTensor strain : R0 := ShiftEnclosure.readAt d 2;
    letTensor orth : R0 := ShiftEnclosure.readAt d 3;
    letTensor s : R0 := ∑ᵀ over [strain,ε] => ε+strain;
    yieldTensors [src,len,s,orth]

def rowSign : TensorMap [R0,R0] [R0] :=
  tensorMap [row,ε] =>
    letTensor s : R0 := ∑ᵀ over [row,ε] => ε+row;
    yieldTensors [s]

/-- Check the five comparisons which only use numbers stored per cell and mode. -/
def boxMargins (tested : Bool) (t : ℤ) :
    TensorMap [Vec 4,Vec 5,Vec 6,R0,R0] [R0,R0,R0,R0,R0] :=
  tensorMap [bc,err,leaf,row,ε] =>
    letTensor source : R0 := ShiftEnclosure.readAt bc 0;
    letTensor len : R0 := ShiftEnclosure.readAt bc 1;
    letTensor slack : R0 := ShiftEnclosure.readAt bc 2;
    letTensor velocity : R0 := ShiftEnclosure.readAt err 0;
    letTensor curl : R0 := ShiftEnclosure.readAt err 1;
    letTensor strain : R0 := ShiftEnclosure.readAt err 2;
    letTensor gradient : R0 := ShiftEnclosure.readAt err 3;
    letTensor period : R0 := ShiftEnclosure.readAt err 4;
    letTensor bc0 : R0 := ShiftEnclosure.readAt leaf 0;
    letTensor bc1 : R0 := ShiftEnclosure.readAt leaf 1;
    letTensor bc2 : R0 := ShiftEnclosure.readAt leaf 2;
    letTensor bp0 : R0 := ShiftEnclosure.readAt leaf 3;
    letTensor bp1 : R0 := ShiftEnclosure.readAt leaf 4;
    letTensor first : R0 := ∑ᵀ over [bc0,source,velocity,ε] =>
      ε+(bc0-2*source*velocity^2);
    letTensor second : R0 := ∑ᵀ over [bc1,slack,ε] => ε+(bc1-slack);
    letTensor third : R0 := ∑ᵀ over [bc2,source,curl,row,period,ε] =>
      let rowCost := if tested then row*(2*Expr.pi*Expr.toReal (.integer t)*period)^2 else 0
      ε+(bc2-(2*source*curl^2+rowCost));
    letTensor fourth : R0 := ∑ᵀ over [bp0,strain,ε] => ε+(bp0-strain);
    letTensor fifth : R0 := ∑ᵀ over [bp1,gradient,len,ε] =>
      ε+(bp1-3/(2*Expr.sqrt 2)*gradient*len);
    yieldTensors [first,second,third,fourth,fifth]

def pairVelocityMargin : TensorMap [Vec 5,Vec 6,R0,R0] [R0] :=
  tensorMap [err,leaf,length,ε] =>
    letTensor gradient : R0 := ShiftEnclosure.readAt err 3;
    letTensor penalty : R0 := ShiftEnclosure.readAt leaf 5;
    letTensor margin : R0 := ∑ᵀ over [penalty,gradient,length,ε] =>
      ε+(penalty-3/(2*Expr.sqrt 2)*gradient/length);
    yieldTensors [margin]

def constantsCheck (s : Layout P mesh) (K : Fin n) : Region P Inputs :=
  ⟨[[],[],[],[]], ((static (s.constants K)).pairMaps slack).pipeMaps constantSigns⟩

def rowWeightCheck (s : Layout P mesh) (K : Fin n) (ι : Tested mesh K) : Region P Inputs :=
  ⟨[[]], ((static (s.rowWeight K ι)).pairMaps slack).pipeMaps rowSign⟩

def modeCheck (s : Layout P mesh) (penalties : PenaltyMaps P mesh)
    (K : Fin n) (ι : Resolved mesh K) : Region P Inputs :=
  let maps := (static (s.constants K)).pairMaps
    ((static (s.errors K)).pairMaps
    ((static (penalties K ι)).pairMaps ((static (s.rowMap K ι)).pairMaps slack)))
  ⟨[[],[],[],[],[]], maps.pipeMaps
    (boxMargins (decide (ι.val ∈ (mesh.cells K).tested)) (2*ι.val.2-ι.val.1))⟩

def pointInputs (s : Layout P mesh) (penalties : PenaltyMaps P mesh)
    (K : Fin n) (ι : Resolved mesh K) : TensorMap (P :: Inputs) [Vec 5,Vec 6,R0,R0] :=
  let length := (clampPoint s.walls K).pipeMaps (s.length K ι)
  (static (s.errors K)).pairMaps
    ((static (penalties K ι)).pairMaps (length.pairMaps slack))

def pointCheck (s : Layout P mesh) (penalties : PenaltyMaps P mesh)
    (K : Fin n) (ι : Resolved mesh K) : Region P Inputs :=
  ⟨[[]], (pointInputs s penalties K ι).pipeMaps pairVelocityMargin⟩

def checks (s : Layout P mesh) (penalties : PenaltyMaps P mesh) : List (Region P Inputs) :=
  (List.finRange n).flatMap fun K =>
    ([constantsCheck s K] ++ ((labelList (mesh.cells K).tested).map (rowWeightCheck s K))) ++
      ((labelList (mesh.cells K).resolved).flatMap fun ι =>
        [modeCheck s penalties K ι,pointCheck s penalties K ι])

/-- Strict slack is the only test premise. Physical points are projected
onto the closed boxes using the mesh's own walls. -/
def certificate (s : Layout P mesh) (penalties : PenaltyMaps P mesh) : Certificate P Inputs where
  premise := premise
  conclusion := (checks s penalties).foldr Region.inter ⟨[],.ret .nil⟩

end AlpogeBuckmaster.Translation.CellBoxReplay
