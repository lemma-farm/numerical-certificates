import Certificate.TreeCandidateProgramTools
import Certificate.ComplexCoordinates
import Certificate.ComplexEnclosure

namespace AlpogeBuckmaster.Translation.ComplexNode
open NumericalCertificates RealNode
open TreeCandidate.Program

/-- Views of the node enclosure and of the assembled signed tree, in native
coordinate order. Integer views use the encoding of the packed tree. -/
structure ComplexPrograms (P : TensorTy) (n pos neg width cols : ℕ) where
  input : TensorMap [P] [CMat n n]
  base : TensorMap [P] [CMat n n]
  pivots : TensorMap [P] [Flags n]
  pivotValue : TensorMap [P] [Vec n]
  plusCols : TensorMap [P] [CMat n pos]
  minusCols : TensorMap [P] [CMat n neg]
  E : TensorMap [P] [Mat n n]
  F : TensorMap [P] [Mat n n]
  weight : TensorMap [P] [Vec n]
  radius : TensorMap [P] [Vec n]
  realIndex : TensorMap [P] [Flags n]
  imagIndex : TensorMap [P] [Flags n]
  imagSign : TensorMap [P] [Vec n]
  factor : TensorMap [P] [R0]
  assembled : TensorMap [P] [Mat width width]
  front : TensorMap [P] [Mat width width]
  treePivot : TensorMap [P] [Flags width]
  treeSlack : TensorMap [P] [Vec width]
  columnOwner : TensorMap [P] [Flags cols]
  columns : TensorMap [P] [Mat width cols]
  placeRe : TensorMap [P] [Flags neg]
  placeIm : TensorMap [P] [Flags neg]

namespace ComplexPrograms

variable (p : ComplexPrograms P n pos neg width cols)

private def coordinatesMap : TensorMap [P] [CMat n width] :=
  (collect (.cons p.realIndex (.cons p.imagIndex (.cons p.imagSign .nil)))).pipeMaps (coordinates n width)

private def indexRegion (f : TensorMap [P] [Flags n]) : Region P (Tests width) :=
  fromKernel (ss := [[n],[n]]) (static f) (optionalIndices n width)

private def rowsRegion : Region P (Tests width) :=
  let args := collect (.cons p.input (.cons p.base (.cons p.pivots (.cons p.pivotValue
    (.cons p.plusCols (.cons p.minusCols (.cons p.E (.cons p.F (.cons p.weight
    (.cons p.radius .nil))))))))))
  fromKernel (ss := [[n],[n,n],[n,n],[n]]) ((static args).pairMaps slack) (rows n pos neg)

private def errorsRegion : Region P (Tests width) :=
  fromKernel (ss := [[n,n],[n,n],[n,n],[n,n]]) ((static (p.E.pairMaps p.F)).pairMaps slack) (errorChecks n)

private def formsRegion : Region P (Tests width) :=
  let args := collect (.cons p.coordinatesMap (.cons p.input (.cons p.base (.cons p.pivots
    (.cons p.radius (.cons p.E (.cons p.F (.cons p.assembled (.cons p.front
    (.cons p.factor .nil))))))))))
  fromKernel (ss := [[],[],[]]) ((static args).pairMaps (vector.pairMaps slack)) (forms n width)

private def pivotsRegion : Region P (Tests width) :=
  let args := collect (.cons p.realIndex (.cons p.imagIndex (.cons p.imagSign (.cons p.pivots
    (.cons p.pivotValue (.cons p.radius (.cons p.treePivot (.cons p.treeSlack
      (.cons p.factor .nil)))))))))
  fromKernel (ss := [[n],[n],[width],[width]]) ((static args).pairMaps slack) (pivotTransport n width)

private def columnsRegion (nodeId : ℕ) : Region P (Tests width) :=
  let raw := collect (.cons p.placeRe (.cons p.placeIm (.cons p.columnOwner (.cons p.columns .nil))))
  let projected := (collect (.cons p.coordinatesMap (.cons p.minusCols (.cons p.factor .nil)))).pipeMaps
    (realColumns n width neg)
  fromKernel (ss := [[cols],[neg],[neg],[width,neg],[width,neg]])
    ((static (raw.pairMaps projected)).pairMaps slack) (columnPlacement width neg cols nodeId)

/-- Run the index, row, quadratic-form, pivot and column-placement residuals
on the same node data and on the supplied real vector and positive slack. -/
def region (nodeId : ℕ) : Region P [Vec width,R0] :=
  (indexRegion p.realIndex).inter ((indexRegion p.imagIndex).inter
    (p.rowsRegion.inter (p.errorsRegion.inter (p.formsRegion.inter
      (p.pivotsRegion.inter (p.columnsRegion nodeId))))))

end ComplexPrograms
end AlpogeBuckmaster.Translation.ComplexNode
