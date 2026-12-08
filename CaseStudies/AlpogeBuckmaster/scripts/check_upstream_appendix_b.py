#!/usr/bin/env python3
"""Check the joint Appendix B implication against its pinned upstream proofs."""

import sys

sys.dont_write_bytecode = True
from check_upstream_field import check_pinned


if __name__ == "__main__":
    check_pinned("UpstreamAppendixBCheck")
    print("Pinned Appendix B implication verified.")
