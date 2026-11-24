#!/usr/bin/env python3
"""Check the native pairing surrogate against the pinned Fourier proofs."""

import sys

sys.dont_write_bytecode = True
from check_upstream_field import check_pinned


if __name__ == "__main__":
    check_pinned("UpstreamPairSurrogateCheck")
    print("Upstream pairing surrogate checks passed.")
