# Coiculescu’s Euler nonuniqueness certificate

[Certificate.lean](Certificate.lean) defines the numerical certificate for the
sector-three Evans function in Matei P. Coiculescu’s Euler nonuniqueness proof.
For a finite contour and time-grid layout, `EulerCertificate.certificate`
uses a single integer tensor of rational witness data. Its obligations cover
the circulation interval, prescribe contour signs and winding, and connect
the Evans enclosures through the coefficient recurrences, whole-step bounds,
and order-16 Taylor steps. `EulerCertificate.validLayouts` is the set of layouts
whose certificates admit a valid witness.

The certificate and its project-specific imports come from
[NonUniqueEuler at `9b29106`](https://github.com/lemma-farm/NonUniqueEuler/tree/9b29106d3566cb9410b896cf3b39cfd9134b602b).
Copyright 2026 Matei P. Coiculescu. Distributed under the
[Apache License, Version 2.0](../../LICENSE).

## Build

Run `lake exe cache get` and then `lake build Certificate` from this directory.
The package uses Lean and Mathlib v4.34.0-rc2. The source project supplies the
released witness and the proof relating certificate validity to the analytic
theorem.
