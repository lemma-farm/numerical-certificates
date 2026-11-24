# Numerical obligations

These modules define the finite layouts, tensor programs and numerical conditions. The [Appendix B certificate](../Translation/CellReductionAppendixB.lean) assembles the tests on one tensor. The [translation inventory](../Translation/README.md) records which paper conditions follow from a passing tensor.

| Numerical component | DSL definitions |
| --- | --- |
| Shared witness for rows, profile, shifts and actuator support | [Row and shift](RowShift.lean), [row-bound check](RowInstance.lean), [actuators and shared walls](RowActuators.lean), [harmonics and frequency](ShapeValues.lean), [combined candidate](ShapeCandidate.lean), [fixed cell weight](CellConstants.lean) |
| Scalar signs, fixed constants, coercivity and smallness | [Scalar certificate](ScalarCertificate.lean), [strict bounds](Scalars.lean) |
| Parameter box, frame, stiff norm and offset | [Parameters](Parameters.lean), [frame and inverse](Frame.lean), [offset](Offset.lean) |
| Tree budgets, quadratic forms and unresolved harmonics | [Signed tree](SignedTree.lean), [real nodes](RealNode.lean), [complex nodes](ComplexNode.lean), [optional coordinates](ComplexCoordinates.lean), [mode bounds](ModeBounds.lean) |
| Spline, jet and profile data shared across field evaluations | [Splines](Splines.lean), [jet splines](JetSpline.lean), [scaled Jacobi conversion](ScaledJet.lean), [step phase](StepPhase.lean), [profile keys](ProfileKey.lean), [profile field](ProfileField.lean), [pressure representative](PressureKey.lean), [packed joined scalar](JoinedScalar.lean) |
| Pointwise field shifts and residuals | [Shift enclosure](ShiftEnclosure.lean), [defect fields](DefectFields.lean) |
| Polynomial cell entries and integrals | [Cell polynomials](CellPolynomials.lean), [cell moments](CellIntegral.lean), [closed-square cover](CellCover.lean) |
| Compact actuator fields and shared physical radius | [Compact field](CompactField.lean), [radius check](FieldRadius.lean), [actuator family with mesh cover](ActuatorSupport.lean) |
| Frozen strain, adjoint size and defect budgets | [Adjoint fields and rates of decay](AdjointShape.lean), [adjoint budgets](Adjoint.lean) |

[Raw obligations](../Claims.lean) · [Correspondence with the paper and outstanding work](../Translation/README.md)
