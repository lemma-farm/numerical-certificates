import Certificate.RealNode

namespace AlpogeBuckmaster.Translation.TreeCandidate.Program
open NumericalCertificates RealNode

abbrev Tests (width : ℕ) := [Vec width,R0]
abbrev Values (P : TensorTy) (A : TensorTy) := TensorMap [P] [A]

def collect : Tuple (Values P) ts → TensorMap [P] ts
  | .nil => .ret .nil
  | .cons m tail => m.pairMaps (collect tail)

def static (m : TensorMap [P] ts) : TensorMap (P :: Tests width) ts :=
  (TensorMap.ret (.cons .here .nil)).pipeMaps m

def vector : TensorMap (P :: Tests width) [Vec width] :=
  .ret (.cons (.next .here) .nil)

def slack : TensorMap (P :: Tests width) [R0] :=
  .ret (.cons (.next (.next .here)) .nil)

def fromKernel {ss : List Shape} (args : TensorMap (P :: Tests width) ts)
    (kernel : TensorMap ts (ss.map fun s => (⟨.real,s⟩ : TensorTy))) : Region P (Tests width) :=
  ⟨ss,args.pipeMaps kernel⟩

def certificate (checks : List (Region P (Tests width))) : Certificate P (Tests width) where
  premise := ⟨[[]],slack⟩
  conclusion := checks.foldr Region.inter ⟨[],.ret .nil⟩

end AlpogeBuckmaster.Translation.TreeCandidate.Program
