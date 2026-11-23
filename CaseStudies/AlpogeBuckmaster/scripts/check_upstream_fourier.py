#!/usr/bin/env python3
"""Check the pinned Fourier formulas for a decoded reference field."""

import sys

sys.dont_write_bytecode = True
from check_upstream_field import PROOFS as FIELD_PROOFS
from check_upstream_field import TARGETS as FIELD_TARGETS
from check_upstream_field import replay


PROOFS = (
    "CertCell.ShapeFieldModes",
    "CertCell.ShapeFieldExpandGrad",
    "CertCell.ShapeFieldExpansion",
    "CertCell.ShapeTypeOneOff",
    "CertCell.ShapeTypeOneOrigin",
    "CertCell.ShapeTypeOneSmooth",
    "CertCell.ShapeTypeTwoOff",
    "CertCell.ShapeTypeTwoOrigin",
    "CertCell.ShapeTypeTwoSmooth",
    "CertCell.ShapeOriginProfile",
    "CertCell.ShapeAngularFactor",
    *FIELD_PROOFS,
)


if __name__ == "__main__":
    replay((*FIELD_TARGETS, "Translation.FourierReferenceCandidate"), "UpstreamFourierCheck.lean",
           PROOFS, prerequisites=("UpstreamFieldCheck",))
    print("Upstream Fourier checks passed.")
