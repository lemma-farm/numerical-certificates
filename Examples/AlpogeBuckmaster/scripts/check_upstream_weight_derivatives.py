#!/usr/bin/env python3
"""Replay pinned chart gluing through the packed coefficient conditions."""

import sys

sys.dont_write_bytecode = True
from check_upstream_field import replay


def select_source(module, source):
    if module != "Breakdown.CertCell.InstanceStatements":
        return source
    start = source.index("def ScalarSmoothOfJoins : Prop")
    stop = source.index("def ScalarDerivativeDecay : Prop", start)
    return (
        "import PaperDefinitions\n\n"
        "namespace Breakdown.CertCell.Instance\n"
        "open CellCert.GivenFields\n"
        "open scoped ContDiff\n\n"
        + source[start:stop]
        + "end Breakdown.CertCell.Instance\n"
    )


if __name__ == "__main__":
    replay(
        ("Translation.CoefficientEnclosurePackedConditions",),
        "UpstreamWeightDerivativeCheck.lean",
        ("CertCell.InstanceSmooth",),
        select_source=select_source,
    )
    print("Upstream weight derivative check passed.")
