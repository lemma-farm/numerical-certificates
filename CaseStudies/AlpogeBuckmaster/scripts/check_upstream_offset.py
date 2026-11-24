#!/usr/bin/env python3
"""Check the packed offset expansion with the pinned field proofs."""

import sys

sys.dont_write_bytecode = True
from check_upstream_field import check_pinned


if __name__ == "__main__":
    check_pinned("UpstreamNativeInputsCheck")
    print("Upstream packed offset expansion checks passed.")
