import Certificate.EnergyLeafMomentMaps
import Translation.EnergyLeafScalarPrograms
import Translation.EnergyLeafQuadrature

namespace AlpogeBuckmaster.Translation.EnergyLeaf

open NumericalCertificates Polynomial
open Breakdown.CellCert.CellAnalysis
noncomputable section

namespace MomentPolynomial

def decode (a : MomentPolynomial P) (w : Tensor P) : Polynomial ℝ :=
  (a.map fun x => Polynomial.monomial x.1 (readReal x.2 w)).sum

end MomentPolynomial

def MomentWalls.decode (b : MomentWalls P) (w : Tensor P) : CellBox :=
  ⟨readReal b.rLo w,readReal b.rHi w, readReal b.zLo w,readReal b.zHi w⟩

def BasisPolynomialMaps.decode (B : BasisPolynomialMaps P Q q) (w : Tensor P) : BasisPolynomials Q q where
  radial j := (B.radial j).decode w
  height j := (B.height j).decode w
  radialFace j := (B.radialFace j).decode w
  heightFace j := (B.heightFace j).decode w

def ComponentTestMomentMaps.decode (m : ComponentTestMomentMaps P Q A) (w : Tensor P) :
    ComponentTestMoments Q A :=
  ⟨fun i j => readReal (m.pair i j) w, fun i j => readReal (m.gram i j) w⟩

def ComponentMomentMaps.decode (m : ComponentMomentMaps P Q q) (w : Tensor P) :
    ComponentMoments Q q where
  radialProj a b := readReal (m.radialProj a b) w
  heightProj a b := readReal (m.heightProj a b) w
  radialInner := m.radialInner.decode w
  heightInner := m.heightInner.decode w
  radialOuter := m.radialOuter.decode w
  heightOuter := m.heightOuter.decode w
  angularAxis := m.angularAxis.decode w
  angularOff := m.angularOff.decode w
  heightMoment a b := readReal (m.heightMoment a b) w
  radialMoment a b := readReal (m.radialMoment a b) w
  radialEndpoint e j := readReal (m.radialEndpoint e j) w
  heightEndpoint e j := readReal (m.heightEndpoint e j) w
  radiusInverse := readReal m.radiusInverse w
  onAxis := decide (readReal m.onAxis w = 1)

end
end AlpogeBuckmaster.Translation.EnergyLeaf
