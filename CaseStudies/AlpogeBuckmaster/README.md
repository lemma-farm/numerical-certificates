# Numerical claims in Alpöge–Buckmaster

In *Finite-time blow-up for the Navier–Stokes equations* (20 November 2026), the authors report that a particular set of data satisfies every condition of Appendix B. All the conditions concern **the same data**. Many contain universal quantifiers over a parameter box, cells, harmonics, time, space, polynomial coefficients or vectors. Replacing them by evaluations on a grid would change the claim. [Paper, §§1.1, 1.5 and Appendix B](https://github.com/tristanbuckmaster/navier-stokes/blob/ad53419de079eb8f95f60313473374624a348546/paper/finite-time-blow-up-navier-stokes.pdf)

[Claims.lean](Claims.lean) gives the seven dependent inputs, all fifteen top-level checks, and the existential statement for the reported example with azimuthal order 19. The local theorem `checks_iff` identifies the checklist in both directions with the authors’ `CellSystemCondition`. Each nested predicate uses the authors’ original definition. [Index of nested conditions](Conditions.md) · [Upstream definition](https://github.com/tristanbuckmaster/navier-stokes/blob/ad53419de079eb8f95f60313473374624a348546/lean/Breakdown/CertCell/StatementDefs.lean#L6223)

The authors identify the certificate by the hash `3f7a335b84b6c7631742cacc5343dfcd11cf72f5221ff79b2b9268790b4b22c5`. They report checking it with 128-bit Arb interval arithmetic through FLINT. The pinned release supplies the definitions and conditional proofs. It omits the certificate bytes and interval computation. Consequently `Passes s` describes what specified decoded data must satisfy, and `ReportedExistence` states the existence claim. Building this package checks the statements and their correspondence to upstream. [Authors’ release notes](https://github.com/tristanbuckmaster/navier-stokes/blob/ad53419de079eb8f95f60313473374624a348546/lean/README.md#appendix-b)

The [local definitions](PaperDefinitions.lean) collect the 19 statement and definition modules in the import closure of the final condition from the 20 November patch. The module names above each section identify the source. Grouping the sections lets Lean load mathlib once for the extraction. The only direct package dependency is mathlib. In particular the relevant angular weight is $(|m|+1/2)^2$, a cell constant may attain zero, and each cell uses the model harmonics that are nonvanishing there. These choices matter when transcribing lower bounds or counting which harmonics couple. [Upstream patch description](https://github.com/tristanbuckmaster/navier-stokes/blob/ad53419de079eb8f95f60313473374624a348546/README.md#state-of-the-lean-text)

## The fifteen checks

The seven inputs are the cell-layer data D, instance X, cell calculus R, tree T, layer entries Y, coercivity numbers N and reduction data B. For example, the type of T already depends on D and R. The equation references in the table locate the corresponding mathematical discussion. The formal definitions include details the paper explicitly leaves to Lean.

| Field of `Checks` | What to verify | Paper |
| --- | --- | --- |
| `cell` | The instance, mesh and local calculus agree. The signed tree, pair surrogates, credits and continuum bounds hold. The pair and cell costs fit the global budget. This field fixes the weight and three numerical constants. | B.1–B.3, especially (B.26)–(B.43) |
| `shape_valueSets` | Check positive period and weight, constancy of the weight, inclusion of the given labels, and closure of the harmonic sets under negation and the prescribed flip, with the zero mode present. | B.1–B.2, coefficients of (B.16) |
| `entry_conditions` | The assembled blocks enclose the local forms. Check row and pressure identities, elimination, gauges, unresolved-mode covers, the far field and tree rows. These include matrix identities and comparisons on subspaces. | B.3, (B.25)–(B.43) |
| `enclosure_numbers` | For every parameter in the domain, the piecewise multiplier weights, profile bounds, period and three enclosure constants satisfy the admissibility clauses. | B.2, (B.14)–(B.20) |
| `coerciveL2_ge` | The explicit square-root expression in the enclosure numbers, weight, coercivity and multiplier coefficient fits the supplied L² constant. | (B.20)–(B.22) |
| `coercivePin_ge` | The square root of pin weight divided by coercivity is at most the supplied pin constant. | (B.22) |
| `certificate` | Check signs, period, actuator and residual bounds, transfer loss, the three smallness inequalities, frame invertibility, adjoint and stiff-coordinate inclusions, and nontriviality. | (7.9), (7.21), (7.23)–(7.29), (7.35)–(7.37); end of B.4 |
| `instantiation` | The profile, pressure and adjoint fields are the functions represented by the shape data and satisfy the associated conditions. | B.1, B.4 |
| `offset_expansion` | The explicit constant, linear and quadratic contributions and their errors bound the parameter offset, including the exterior remainder. | (B.57)–(B.59) |
| `shift_numbers` | Bound the reference-to-centre and centre-to-parameter shifts in sup norm and gradient norms, then check the weighted sums. | (B.47)–(B.48) |
| `frozen_form` | Bounds on the reference gradient and stretching supply the advertised model form bound. | B.4, Lemma B.9 |
| `adjoint_quadratic` | Bound the quadratic pairing with each active adjoint in terms of its spatial norm and the weight. | B.4, Lemma B.10 |
| `adjoint_links` | Identify the adjoint quantities in the defect estimates with the functions and expansion entries used elsewhere. | B.4, Lemmas B.11–B.13 |
| `potential_entries` | Check shape parameters, potential expansions and pin data, and identify the reconstructed potentials and pins. | B.4, Lemmas B.11–B.12 |
| `adjoint_defect` | For each active adjoint, check the dual bounds on centre, fitted, free and time-dependent terms and their combined budget. | B.4, (B.50)–(B.56) |

Section 7 also contains estimates quantified over arbitrary perturbations. Proposition B.14 derives these from Appendix B. For example, (7.18) is the resulting a priori estimate, and (B.39)–(B.40) are tree conditions used to obtain it. The authors distinguish the paper’s Section 7 certificate from the stronger formal definition in their comparison. [Appendix B and Theorem 7.1 correspondence](https://github.com/tristanbuckmaster/navier-stokes/blob/ad53419de079eb8f95f60313473374624a348546/lean/README.md)

## Reading the inequalities on a candidate

For example, let $F^a_\alpha$ be the residual field chosen for parameter $\alpha$ and let $e_k$ be the weighted row fields. Write $[F]^2=\sum_k\langle F,e_k\rangle_H^2$. Three checks in (7.23)–(7.24) concern the **same residual**. For every $\alpha\in K$ they require

$$
\|F^a_\alpha\|_H\le\delta(\alpha)\le\delta_{\max},\qquad
[F^a_\alpha]\le\delta_0(\alpha),\qquad
c_1\delta(\alpha)+\delta_0(\alpha)+c_2|\bar\ell(\alpha)|
\le (1-\vartheta)\varepsilon.
$$

Here $\vartheta=(c_1+c_0)c_r$, and Appendix B sets $\bar\ell=0$. Taking the norm of a least-squares residual on a sample mesh, as in the construction of the approximate profile, would give a different quantity. The numerical smallness assumptions then read

$$
\begin{aligned}
2c_Lc_w M &< 1,\\
4\varepsilon^2\left[\frac1{w_*}+\frac{2S_{\max}}m
\left(c_3+\frac{b_*}{\omega}+\frac1{c_L}\right)\right] &\le M^2,\\
4\varepsilon^2\left[\frac1{w_*}+\frac{2S_{\max}}m c_3\right]+
\frac{4S_{\max}}m\varepsilon\left[\delta_{\max}+2c_w\varepsilon M+
\frac{2b_*}{\omega}\varepsilon\right]&\le M^2 .
\end{aligned}
$$

The middle inequality (7.26) is a certificate condition even though the authors say their subsequent paper proof does not use it. In Lean these are the fields `small_first`, `small_second` and `small_third` inside `certificate`. [Paper, pp. 32–34](https://github.com/tristanbuckmaster/navier-stokes/blob/ad53419de079eb8f95f60313473374624a348546/paper/finite-time-blow-up-navier-stokes.pdf#page=32)

As a local example, (B.29) requires $f_2\ge0$, $0\le t\le f_1^*$, $f_0^*\ge0$ and $f_{01}^2\le4(f_1^*-t)f_0^*$ throughout the region assigned to an unresolved harmonic. On the unbounded regions in (B.30) there are separate exterior bounds and a Hardy constant $\Lambda_0$. At a tree node, (B.39) compares quadratic forms on every vector and (B.40) bounds each weighted row sum. These three kinds of quantification are retained by the definitions under `cell` and `entry_conditions`. [Paper, pp. 58–63](https://github.com/tristanbuckmaster/navier-stokes/blob/ad53419de079eb8f95f60313473374624a348546/paper/finite-time-blow-up-navier-stokes.pdf#page=58)

## Published numbers

| Quantity | Report | Location and status |
| --- | --- | --- |
| Weight, coercivity, pin weight, row-weight ceiling | 39/50, 3/50, 1000, 400(1 + 2⁻¹⁸) | Fixed inputs in B.1–B.3; see `CellHypothesis` |
| Stretch constants | √(7/2), √(9/2) | B.2–B.3; the second accommodates a polynomial model whose trace may be nonzero |
| Coercivity and smallness constants | c₁ ≥ 50/3, c₀ > 81.64, c₂ > 129, c<sub>L</sub> > 98.3, M < 0.01695, ε < 0.0075 | p. 70, consequences of (B.22), (7.21), (7.25), (7.27); recorded as `ReportedScalarBounds` |
| Distance of the exact profile from one approximate profile | Strictly below 0.017 in homogeneous H¹, uniformly in time | §1.1, from (7.38) and the bounds on M |
| Symmetry | κ = 19; rotation by 2π/19 about the third axis, half-turn about the first axis, rotation by π/19 after half a period | §1.1, C.1; exact choices and relations |
| Computed period and gradient | Period ≈ 0.36; gradient L² norm of order 10⁴ at all times; variation over one period below one part in 1,000 of its value | §1.1, C.1; observations on the computed approximate field |
| Vorticity plots | Levels 50 and 85, approximately 0.30 and 0.51 of the maximum; slice at height 6.5; nineteen spiral arms | Figs. 1–3, C.1; plotting values and observed geometry |
| Far-field diagnostic | Weighted suprema of the field and its first two derivatives peak at radii between 10 and 100; the decay constant is of order 10⁵ | C.1, Fig. 4; reported numerical scale |

The approximate period and orders of magnitude have no certified tolerance in the paper. Appendix C also records how the example was found. The trial and test exponents in C.2 are respectively (h₀,h) = (2,1) and h = 3. Each Newton solve stops after at most five steps. Continuation starts near g = 0.502 with wave numbers 14–20 and reaches g = 1/2, viscosity one, and wave number 19. There are nine final discretizations; the first three vary viscosity, the fourth fixes the period used for the last five. In C.4 the two frame rates have magnitude 2π/(19 S̄). These are construction parameters and diagnostics; they supply no substitute for the bounds on the final residual in (7.23). [Appendix C](https://github.com/tristanbuckmaster/navier-stokes/blob/ad53419de079eb8f95f60313473374624a348546/paper/finite-time-blow-up-navier-stokes.pdf#page=70)

## Build

From this folder, run `lake exe cache get` and `lake build`. Both packages use Lean and mathlib v4.36.0. The upstream extraction is from the authors’ Lean v4.33.1 release. The raw target `lake build Claims` uses only the local definitions and mathlib. The full case-study build also compiles the repository’s DSL and interpreter with the case-study toolchain for the translation proofs. Run `python3 scripts/check_upstream_appendix_b.py` from this folder to compare all 19 extracted modules with the pinned definitions and check the joint Appendix B implication with the upstream analytic proofs. This command fetches the upstream source and reuses the case study’s mathlib build.

## DSL translation

The [certificate folder](Certificate/) contains the numerical obligations expressed in the DSL. The [auxiliary lemmas](Auxiliary/) support these programs. The [joint theorem](scripts/UpstreamAppendixBCheck.lean) proves that existence of a passing tensor implies `ReportedExistence` at azimuthal order 19. The [translation inventory](Translation/README.md) maps the finite checks to all fifteen paper conditions on its decoded tuple.
