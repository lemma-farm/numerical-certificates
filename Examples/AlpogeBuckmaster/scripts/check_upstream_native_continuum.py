#!/usr/bin/env python3
"""Check the joined native continuum certificate with the pinned spline proofs."""

import sys

sys.dont_write_bytecode = True
from check_upstream_fourier import FIELD_TARGETS, PROOFS, replay


if __name__ == "__main__":
    # The Fourier proofs and chart gluing share the full InstanceStatements module.
    replay(
        (
            *FIELD_TARGETS,
            "Translation.FourierReferenceCandidate",
            "Translation.WeightEnclosureReductionChecked",
            "Translation.CellReductionNativeContinuum",
            "Translation.InstanceDataReductionNativeInputs",
        ),
        "UpstreamNativeContinuumCheck.lean",
        ("CertCell.InstanceSmooth", *PROOFS),
        prerequisites=("UpstreamFieldCheck", "UpstreamFourierCheck"),
    )
    print("Upstream native continuum check passed.")
