# Alpöge–Buckmaster numerical certificate

[Certificate.lean](Certificate.lean) exposes `appendixBCertificate`, the DSL program for the numerical checks in Appendix B of *Finite-time blow-up for the Navier–Stokes equations*. One packed tensor supplies the mesh, basis and polynomial data, signed tree, and bounds used in the scalar, cell and layer-entry checks. The inclusion uses exact real semantics. [Numerical obligations by component](Certificate/README.md) · [Paper, Appendix B](https://github.com/tristanbuckmaster/navier-stokes/blob/ad53419de079eb8f95f60313473374624a348546/paper/finite-time-blow-up-navier-stokes.pdf)

The published claim uses one candidate at azimuthal order 19 for all fifteen checks. [Claims.lean](Claims.lean) defines the seven dependent inputs and the full checklist, and proves its equivalence with the authors’ `CellSystemCondition`. The joint theorem decodes all seven records from a passing tensor and proves all fifteen checks on that tuple. Its validity corollary gives the stated Appendix B existence claim. [Joint theorem](scripts/UpstreamAppendixBCheck.lean) · [Predicate index](Conditions.md) · [Translation inventory](Translation/README.md) · [Upstream definitions](https://github.com/tristanbuckmaster/navier-stokes/blob/ad53419de079eb8f95f60313473374624a348546/lean/Breakdown/CertCell/StatementDefs.lean#L6223)

The authors identify their witness by SHA-256 `3f7a335b84b6c7631742cacc5343dfcd11cf72f5221ff79b2b9268790b4b22c5` and report checking it with 128-bit Arb interval arithmetic through FLINT. The passing-witness implication is conditional on a tensor satisfying the numerical certificate. [Authors’ release notes](https://github.com/tristanbuckmaster/navier-stokes/blob/ad53419de079eb8f95f60313473374624a348546/lean/README.md#appendix-b)

## Build

From this directory, run `lake exe cache get` and then `lake build` for the DSL certificate. Run `lake build Claims` for the raw checklist or `lake build Claims Certificate CertificateBlocks Auxiliary Translation` to build every local module, including the translation proofs. The package uses Lean and mathlib v4.36.0. [PaperDefinitions.lean](PaperDefinitions.lean) records the source modules imported from the authors’ Lean v4.33.1 release.

To verify the joint Appendix B implication against the pinned upstream proofs, run `python3 scripts/check_upstream_appendix_b.py` from this directory. The script fetches the upstream Lean source and reuses this package’s mathlib build.
