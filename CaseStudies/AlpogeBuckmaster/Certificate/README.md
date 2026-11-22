# Numerical obligations

These modules define the finite witness layouts, tensor programs and certificate conditions implemented so far. Several entries compute quantities consumed by a condition. The single certificate for all fifteen raw checks is still under construction.

| Numerical component | DSL definitions |
| --- | --- |
| Scalar signs, fixed constants, coercivity and smallness | [Scalar certificate](ScalarCertificate.lean), [strict bounds](Scalars.lean) |
| Parameter box, frame, stiff norm and offset | [Parameters](Parameters.lean), [frame and inverse](Frame.lean), [offset](Offset.lean) |
| Tree budgets, quadratic forms and unresolved harmonics | [Signed tree](SignedTree.lean), [real nodes](RealNode.lean), [complex nodes](ComplexNode.lean), [mode bounds](ModeBounds.lean) |
| Spline, jet and profile data shared across field evaluations | [Splines](Splines.lean), [jet splines](JetSpline.lean), [step phase](StepPhase.lean), [profile keys](ProfileKey.lean), [profile field](ProfileField.lean) |
| Pointwise field shifts and residuals | [Shift enclosure](ShiftEnclosure.lean), [defect fields](DefectFields.lean) |
| Polynomial cell entries and integrals | [Cell polynomials](CellPolynomials.lean), [cell moments](CellIntegral.lean) |
| Frozen strain, adjoint size and defect budgets | [Adjoint](Adjoint.lean) |

[Raw obligations](../Claims.lean) · [Correspondence with the paper and outstanding work](../Translation/README.md)
