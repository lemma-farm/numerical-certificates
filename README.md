# Numerical certificates

An algebraic intermediate representation for statements of the form
**there exists a witness tensor p such that I(p) ⊆ O(p)**.
Both regions are described by finite tensor programs and strict positivity of their real outputs.

Read the [informal specification](SPEC.md) for the scalar vocabulary, finite-sum semantics, matrix multiplication and sparse assembly examples. The [formal contract](NumericalCertificates/Contract.lean) defines the syntax, and the [exact interpreter](NumericalCertificates/Real.lean) gives each certificate its meaning as a Lean proposition. The [DSL](NumericalCertificates/DSL.lean) and [auxiliary constructions](NumericalCertificates/Auxiliary.lean) provide notation, worked examples and lemmas.

Build from this directory with `lake build`. The package uses Lean and mathlib v4.36.0.

## Examples

Each example has a separate Lean package with a `Certificate.lean` entry point.

- [Alpöge–Buckmaster](Examples/AlpogeBuckmaster/README.md) expresses the Appendix B numerical contract.
- [Coiculescu](Examples/Coiculescu/README.md) expresses the numerical contract for the Euler example.
