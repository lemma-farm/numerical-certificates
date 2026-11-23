import Certificate.CoefficientEnclosureAggregate
import Auxiliary.CoefficientEnclosurePoint

namespace AlpogeBuckmaster.Translation.CoefficientEnclosure
open NumericalCertificates RealNode
open Breakdown.CertCell (ModeCoefficients)
open ModeCover (scalarArgs)
open TensorMap (pipeMaps_eval pairMaps_eval)
open private EpsRows MuRows foldRows zeroEps zeroMu addEps addMu combineRows
  from Certificate.CoefficientEnclosureAggregate
open private PointData.combine from Auxiliary.CoefficientEnclosurePoint
open private sumPositions lookup from NumericalCertificates.Real
open private withInputs inputRefs liftRefs withBound withVars scalarSlot from NumericalCertificates.DSL
noncomputable section

def coefficientGlobals (p : PointData nE nM) : Tuple Tensor CoefficientGlobals :=
  scalarArgs [p.convD,p.convZ,p.hessD,p.hessZ,p.c,p.weight]

def coefficientOutputs (p : ModeCoefficients) : Tuple Tensor CoefficientOutputs :=
  scalarArgs [p.hess,p.curlHess,p.curl,p.strain,p.velocity]

private def epsCoordinates (p : EpsTerms) : Fin 5 → ℝ :=
  ![p.share,p.curlGain,p.curlLoss,p.strainLoss,p.velocityLoss]

private def muCoordinates (p : MuTerms) : Fin 3 → ℝ :=
  ![p.strainLoss,p.velocityGain,p.velocityLoss]

private def epsRowsArgs (u : Fin 5 → ℝ) : Tuple Tensor EpsRows :=
  scalarArgs [u 0,u 1,u 2,u 3,u 4]

private def muRowsArgs (u : Fin 3 → ℝ) : Tuple Tensor MuRows :=
  scalarArgs [u 0,u 1,u 2]

local macro "expand_scalar_rows" : tactic =>
  `(tactic| (
    dsimp only [CoefficientGlobals, CoefficientOutputs, EpsRows, MuRows, List.cons_append, List.nil_append]
    simp only [scalarArgs, Tuple.append, withInputs, inputRefs, liftRefs, withBound,
      withVars, scalarSlot, TensorMap.eval, Step.eval, selectTensors, sumPositions, lookup,
      Expr.eval, Tuple.get]))

private theorem addEps_eval (u v : Fin 5 → ℝ) :
    addEps.eval ((epsRowsArgs u).append (epsRowsArgs v)) = epsRowsArgs (fun i => u i + v i) := by
  unfold addEps epsRowsArgs
  expand_scalar_rows
  simp [Coord]

private theorem addMu_eval (u v : Fin 3 → ℝ) :
    addMu.eval ((muRowsArgs u).append (muRowsArgs v)) = muRowsArgs (fun i => u i + v i) := by
  unfold addMu muRowsArgs
  expand_scalar_rows
  simp [Coord]

private theorem foldRows_eval (zero : TensorMap Γ rows) (add : TensorMap (rows ++ rows) rows)
    (env : Tuple Tensor Γ) (encode : (Fin k → ℝ) → Tuple Tensor rows)
    (zero_eval : zero.eval env = encode (fun _ => 0))
    (add_eval : ∀ u v, add.eval (Tuple.append (encode u) (encode v)) =
      encode (fun i => u i + v i))
    (n : ℕ) (programs : Fin n → TensorMap Γ rows) (values : Fin n → Fin k → ℝ)
    (eval : ∀ j, (programs j).eval env = encode (values j)) :
    (foldRows zero add n programs).eval env = encode (fun i => ∑ j, values j i) := by
  induction n with
  | zero => simpa only [foldRows, Finset.univ_eq_empty, Finset.sum_empty] using zero_eval
  | succ n ih =>
    rw [foldRows, pipeMaps_eval, pairMaps_eval, eval, ih _ _ (fun i => eval i.succ), add_eval]
    exact congrArg encode (funext fun i => (Fin.sum_univ_succ (fun j => values j i)).symm)

private theorem combineRows_eval (p : PointData nE nM) (e : Fin nE → EpsTerms)
    (m : Fin nM → MuTerms) :
    combineRows.eval ((coefficientGlobals p).append
      ((epsRowsArgs (fun i => ∑ j, epsCoordinates (e j) i)).append
        (muRowsArgs (fun i => ∑ j, muCoordinates (m j) i)))) =
      coefficientOutputs (PointData.combine p e m) := by
  unfold combineRows coefficientGlobals epsRowsArgs muRowsArgs coefficientOutputs PointData.combine
  expand_scalar_rows
  have sub {V : Kind → Type} (x y : Expr V .real) (env : ∀ {k}, V k → Scalar k) :
      (x - y).eval env = (x.eval env : ℝ) - y.eval env := rfl
  have div {V : Kind → Type} (x y : Expr V .real) (env : ∀ {k}, V k → Scalar k) :
      (x / y).eval env = (x.eval env : ℝ) / y.eval env := rfl
  simp [Coord, epsCoordinates, muCoordinates, sub, div, Expr.eval, lookup, Tuple.get]

attribute [local irreducible] epsProgram muProgram

/-- The combined finite program reproduces the coefficients from its sampled inputs. -/
theorem coefficientMap_eval (eps : Fin nE → TensorMap Γ EpsArgs) (mu : Fin nM → TensorMap Γ MuArgs)
    (globals : TensorMap Γ CoefficientGlobals) (env : Tuple Tensor Γ) (p : PointData nE nM)
    (eps_eval : ∀ i, (eps i).eval env = (p.eps i).args p.supVort p.supGradVort)
    (mu_eval : ∀ i, (mu i).eval env = (p.mu i).args p.cμ p.harmonicSum)
    (globals_eval : globals.eval env = coefficientGlobals p) :
    (coefficientMap eps mu globals).eval env = coefficientOutputs p.coefficients := by
  let e i := (p.eps i).terms p.supVort p.supGradVort
  let m i := (p.mu i).terms p.cμ p.harmonicSum
  have evalEps (i : Fin nE) :
      ((eps i).pipeMaps epsProgram).eval env = epsRowsArgs (epsCoordinates (e i)) := by
    rw [pipeMaps_eval, eps_eval, epsProgram_eval]
    rfl
  have evalMu (i : Fin nM) :
      ((mu i).pipeMaps muProgram).eval env = muRowsArgs (muCoordinates (m i)) := by
    rw [pipeMaps_eval, mu_eval, muProgram_eval]
    rfl
  have summedEps := foldRows_eval (zeroEps Γ) addEps env epsRowsArgs rfl addEps_eval nE
    (fun i => (eps i).pipeMaps epsProgram) (fun i => epsCoordinates (e i)) evalEps
  have summedMu := foldRows_eval (zeroMu Γ) addMu env muRowsArgs rfl addMu_eval nM
    (fun i => (mu i).pipeMaps muProgram) (fun i => muCoordinates (m i)) evalMu
  rw [coefficientMap, pipeMaps_eval, pairMaps_eval, pairMaps_eval, globals_eval, summedEps, summedMu,
    combineRows_eval p e m, PointData.coefficients_eq, PointData.terms]

end
end AlpogeBuckmaster.Translation.CoefficientEnclosure
