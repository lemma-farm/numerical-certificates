import Translation.TreeRowNative

namespace AlpogeBuckmaster.Translation.TreeRowNative

open NumericalCertificates Breakdown.CertCell CellCalculus
open Breakdown.CellCert.CellFormula

/-- Preserve the resolved label through the dependent variable cast. -/
theorem castSigma_fst {A B : Type} (index : A = B) {f : A → Type} {g : B → Type}
    (families : ∀ a, f a = g (cast index a)) (eq : Sigma f = Sigma g) (a : Sigma f) :
    (cast eq a).1 = cast index a.1 := by
  subst B
  have same : f = g := funext families
  subst g
  rfl

/-- Replacing one datum commutes with transport of the resolved variable family. -/
theorem castSigma_replace {A B : Type} (index : A = B) {f : A → Type} {g : B → Type}
    (families : ∀ a, f a = g (cast index a)) (eq : Sigma f = Sigma g) (a : Sigma f)
    (data : f a.1 = g (cast eq a).1) (d : f a.1) :
    cast eq ⟨a.1,d⟩ = ⟨(cast eq a).1,cast data d⟩ := by
  subst B
  have same : f = g := funext families
  subst g
  rfl

/-- The side-velocity constructor survives an equality of all six datum indices. -/
theorem cast_sideVelocity {M N : Finset ℤ} {Q Q' q q' sides sides' pres pres' corners corners' : ℕ}
    (modes : M = N) (coef : Q = Q') (degree : q = q') (segments : sides = sides')
    (pressure : pres = pres') (vertices : corners = corners')
    (eq : CellDatum M Q q sides pres corners = CellDatum N Q' q' sides' pres' corners')
    (n : N) (s : Fin sides') (c : Fin 3) (i : ℕ) (hi : i < q+2) (hi' : i < q'+2) :
    cast eq (CellDatum.sideVelocity (cast (congrArg (fun m : Finset ℤ => (↥m : Type)) modes.symm) n)
      (s.cast segments.symm) c ⟨i,hi⟩) = CellDatum.sideVelocity n s c ⟨i,hi'⟩ := by
  subst N Q' q' sides' pres' corners'
  rfl

end AlpogeBuckmaster.Translation.TreeRowNative
