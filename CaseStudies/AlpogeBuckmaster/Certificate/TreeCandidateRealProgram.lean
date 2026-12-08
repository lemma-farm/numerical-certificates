import Certificate.TreeCandidateProgramTools

namespace AlpogeBuckmaster.Translation.TreeCandidate.Program
open NumericalCertificates RealNode

structure RealPrograms (P : TensorTy) (width pos cols : ℕ) where
  input : Values P (Mat width width)
  base : Values P (Mat width width)
  assembled : Values P (Mat width width)
  front : Values P (Mat width width)
  E : Values P (Mat width width)
  F : Values P (Mat width width)
  pivots : Values P (Flags width)
  pivotValue : Values P (Vec width)
  weight : Values P (Vec width)
  radius : Values P (Vec width)
  treeSlack : Values P (Vec width)
  plusCols : Values P (Mat width pos)
  minusCols : Values P (Mat width cols)

abbrev RealShapes (width : ℕ) : List Shape :=
  [[],[width,width],[width,width],[width],[width,width],[width,width],
    [width,width],[width,width],[width],[],[width]]

def RealPrograms.argsMap (d : RealPrograms P width pos cols) :
    TensorMap (P :: Tests width) [Mat width width,Mat width width,Mat width width,Mat width width,
      Mat width width,Mat width width,Flags width,Vec width,Vec width,Vec width,Vec width,
      Mat width pos,Mat width cols,Vec width,R0] :=
  let fields := collect (.cons d.input (.cons d.base (.cons d.assembled (.cons d.front
    (.cons d.E (.cons d.F (.cons d.pivots (.cons d.pivotValue (.cons d.weight
    (.cons d.radius (.cons d.treeSlack (.cons d.plusCols (.cons d.minusCols .nil)))))))))))))
  (static fields).pairMaps (vector.pairMaps slack)

def RealPrograms.region (d : RealPrograms P width pos cols) : Region P (Tests width) :=
  fromKernel (ss := RealShapes width) d.argsMap (residuals width pos cols)

end AlpogeBuckmaster.Translation.TreeCandidate.Program
