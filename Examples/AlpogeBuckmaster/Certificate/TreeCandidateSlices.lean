import Certificate.TreeCandidateProgramTools
import Certificate.SignedTree

namespace AlpogeBuckmaster.Translation.TreeCandidate.Program
open NumericalCertificates RealNode SignedTree

abbrev NodeColumns (nodes rows cols : ℕ) : TensorTy := ⟨.real,[nodes,rows,cols]⟩

def formAt (node : Fin nodes) : Values (NodeColumns nodes rows cols) (Mat rows cols) :=
  tensorMap [a] =>
    letTensor row : Mat rows cols := ∑ᵀ (i,j) over [a[k,i,j] as z] => z * δ[k, .integer node.val];
    yieldTensors [row]

def realRowAt (node : Fin rows) : Values (Mat rows cols) (Vec cols) :=
  tensorMap [a] =>
    letTensor row : Vec cols := ∑ᵀ (j) over [a[k,j] as z] => z * δ[k, .integer node.val];
    yieldTensors [row]

def flagRowAt (node : Fin rows) : Values ⟨.int,[rows,cols]⟩ (Flags cols) :=
  tensorMap [a] =>
    letTensor row : Flags cols := ∑ᵀ (j) over [a[k,j] as z] => z * δ[k, .integer node.val];
    yieldTensors [row]

def placeForm (leaf : Fin leaves) : Values (Mat width width) (Forms leaves width) :=
  tensorMap [a] =>
    letTensor form : Forms leaves width := ∑ᵀ (l,i,j) over [a[i,j] as z] => z * δ[l, .integer leaf.val];
    yieldTensors [form]

def addForms : TensorMap [Forms leaves width, Forms leaves width] [Forms leaves width] :=
  tensorMap [a,b] =>
    letTensor forms : Forms leaves width := ∑ᵀ (l,i,j) over [a[l,i,j] as z,b[l,i,j] as w] => z + w;
    yieldTensors [forms]

def zeroForms : Values P (Forms leaves width) :=
  tensorMap [_w] =>
    letTensor forms : Forms leaves width := ∑ᵀ (_l,_i,_j) over [] => 0;
    yieldTensors [forms]

private def stackList (maps : Fin leaves → Values P (Mat width width)) (ids : List (Fin leaves)) :
    Values P (Forms leaves width) :=
  ids.foldr (fun leaf tail => ((maps leaf).pipeMaps (placeForm leaf)).pairMaps tail |>.pipeMaps addForms) zeroForms

def stackForms (maps : Fin leaves → Values P (Mat width width)) : Values P (Forms leaves width) :=
  stackList maps (List.finRange leaves)

end AlpogeBuckmaster.Translation.TreeCandidate.Program
