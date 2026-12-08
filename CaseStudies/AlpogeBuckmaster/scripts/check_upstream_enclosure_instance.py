#!/usr/bin/env python3
"""Check the cumulative enclosure and instance with pinned field proofs."""

import sys

sys.dont_write_bytecode = True
from check_upstream_fourier import FIELD_TARGETS, PROOFS, replay


if __name__ == "__main__":
    replay(
        (
            *FIELD_TARGETS,
            "Translation.FourierReferenceCandidate",
            "Translation.EnclosureInstanceIntegration",
            "Translation.CellReductionNativeEnclosure",
            "Translation.InstanceDataReductionNativeInputs",
        ),
        "UpstreamNativeEnclosureCheck.lean",
        PROOFS,
        prerequisites=("UpstreamFieldCheck", "UpstreamFourierCheck", "UpstreamEnclosureInstanceCheck"),
    )
    print("Upstream enclosure and instance checks passed.")
