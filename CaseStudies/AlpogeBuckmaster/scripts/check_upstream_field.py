#!/usr/bin/env python3
"""Check the pinned authors' field proofs against the case-study definitions."""

import io
import os
from pathlib import Path
import re
import subprocess
import tarfile
from tempfile import TemporaryDirectory


CASE = Path(__file__).resolve().parents[1]
REVISION = "ad53419de079eb8f95f60313473374624a348546"
UPSTREAM = "https://codeload.github.com/tristanbuckmaster/navier-stokes/tar.gz/"
TARGETS = ("Translation.OrbitEvaluationField", "Translation.InstanceDataReduction", "Translation.StepShape")
PROOFS = (
    "CertCell.ShapeJetValid",
    "CertCell.ShapeClosureData",
    "CertCell.ShapeKeyConj",
    "CertCell.ShapeKeyFlip",
    "CellReduction.InstStepPhase",
    "CellReduction.InstMovedParams",
)
IMPORT = re.compile(r"^(?:public )?import (\S+)$", re.MULTILINE)


def check_extraction(archive):
    """Compare each extracted declaration with the pinned upstream import closure."""
    paper = (CASE / "PaperDefinitions.lean").read_text(encoding="utf-8")
    parts = re.split(r"^/- (Breakdown\.\S+) -/\n", paper, flags=re.MULTILINE)[1:]
    sections = dict(zip(parts[::2], parts[1::2]))
    pending = ["Breakdown.CertCell.StatementDefs"]
    checked = set()
    while pending:
        name = pending.pop()
        if name in checked:
            continue
        checked.add(name)
        path = f"navier-stokes-{REVISION}/lean/{name.replace('.', '/')}.lean"
        source = archive.extractfile(path).read().decode()
        pending.extend(module for module in IMPORT.findall(source) if module.startswith("Breakdown."))
        body = [line for line in IMPORT.sub("", source).splitlines() if line.strip()]
        local = sections[name].replace("«given»", "given")
        if name == "Breakdown.FracCell.StatementDefs":
            local = local.replace("((S.piece i j).coeff μ)", "(MvPolynomial.coeff μ (S.piece i j))")
            local = local.replace("decreasing_by simp_wf", "decreasing_by all_goals simp_wf")
        if name == "Breakdown.CertCell.StatementDefs":
            # The extraction omits a final empty namespace block.
            empty = ["section", "open Breakdown.CertCell", "namespace Breakdown",
                     "namespace CellLayerSystem", "end CellLayerSystem", "end Breakdown", "end"]
            if body[-len(empty):] != empty:
                raise ValueError(f"Unexpected final namespace block in {name}")
            body = body[:-len(empty)]
        # Flattening adds a section around each file and closes implicit sections
        # that the standalone compiler closes at end of file.
        ends = 1 if name in {"Breakdown.FracCell.StatementDefs", "Breakdown.FracCell.MeshSkeletonSegment",
                             "Breakdown.CertCell.StatementDefs"} else 2
        expected = ["section", *body, *(["end"] * ends)]
        if [line for line in local.splitlines() if line.strip()] != expected:
            raise ValueError(f"Extracted declarations differ from pinned source in {name}")
    if checked != set(sections) or len(sections) != len(parts) // 2:
        raise ValueError("Extracted module inventory differs from the upstream import closure")
    print(f"Verified all {len(checked)} extracted modules against the pinned source.", flush=True)


def selected_proofs(source, dependency, header_end, footer_start, *ranges):
    header = IMPORT.sub("", source[:source.index("\n" + header_end)]).lstrip()
    bodies = []
    for first, following in ranges:
        start = source.index("\n" + first)
        bodies.append(source[start:source.index("\n" + following, start)])
    return f"import {dependency}\n\n" + header + "".join(bodies) + source[source.index("\n" + footer_start):]


def build_proofs(archive, root, env, proofs=PROOFS, select_source=None):
    paper = (CASE / "PaperDefinitions.lean").read_text(encoding="utf-8")
    flattened = set(re.findall(r"^/- (Breakdown\.\S+) -/$", paper, re.MULTILINE))
    built = set()

    def build(module):
        if module in built or not module.startswith("Breakdown."):
            return
        relative = Path(*module.split(".")).with_suffix(".lean")
        source = archive.extractfile(f"navier-stokes-{REVISION}/lean/{relative.as_posix()}").read().decode()
        if select_source is not None:
            source = select_source(module, source)
        if module == "Breakdown.CertCell.InstanceStatements":
            # The old namespace alias no longer supports dot notation in mathlib v4.36.
            source = source.replace("Measure.QuasiMeasurePreserving", "QuasiMeasurePreserving")
        # The Fourier branch uses frame smoothness and planar phase regularity.
        # Keep the original declarations that supply those two facts.
        if module == "Breakdown.FracCell.GivenProfilePowerFieldJumpsPieces":
            source = selected_proofs(source, "PaperDefinitions", "def modeTerm ", "end ProfilePowerJumpsPieces",
                                     ("private lemma coord_div_norm_contDiffOn ", "theorem SymbolW.comp "))
        elif module == "Breakdown.FracCell.GivenAuxActuatorOpen":
            source = selected_proofs(source, "PaperDefinitions", "def modeFieldOf ", "end GivenFields",
                                     ("private theorem exp_arg_int ", "private theorem field_contDiffAt_gen "),
                                     ("theorem planePhase_contDiff ", "private theorem field_contDiffAt_gen' "))
        elif module == "Breakdown.FracCell.GivenAuxPinSmoothLocal":
            source = selected_proofs(source, "Breakdown.FracCell.GivenAuxActuatorOpen", "section Tame",
                                     "end GivenFields", ("private def planeMap ", "private theorem tame_contDiff "))
        elif module == "Breakdown.CertCell.ShapeTypeTwoOff":
            # Use the operator norm lemma directly for the curried bilinear map.
            for bound in ("hua", "(bu b hb)"):
                source = source.replace(f"mul_le_mul_of_nonneg_left {bound} (norm_nonneg _)",
                                        f"mul_le_mul_of_nonneg_left {bound} (ContinuousLinearMap.opNorm_nonneg B)")
        # Lean v4.36 reserves this identifier.
        source = re.sub(r"(?<!«)\bgiven\b(?!»)", "«given»", source)

        def redirect(match):
            imported = match[1]
            if imported in flattened:
                return "import PaperDefinitions"
            build(imported)
            return match[0]

        path = root / relative
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(IMPORT.sub(redirect, source), encoding="utf-8")
        subprocess.run(["lean", "-Dlinter.unusedVariables=false", "-Dlinter.deprecated=false", "--root", str(root),
                        "-o", str(path.with_suffix(".olean")), str(path)],
                       cwd=CASE, env=env, check=True)
        built.add(module)

    for target in proofs:
        build(f"Breakdown.{target}")


def replay(targets, check, proofs=PROOFS, prerequisites=(), select_source=None):
    env = os.environ.copy()
    env.setdefault("LEAN_NUM_THREADS", "2")
    subprocess.run(["lake", "build", *targets], cwd=CASE, env=env, check=True)
    lean_path = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=CASE, text=True).strip()
    print(f"Checking the upstream Lean proofs at {REVISION}.", flush=True)
    source = subprocess.check_output(["curl", "-fsSL", UPSTREAM + REVISION])
    with TemporaryDirectory(prefix="upstream-field-") as tmp, tarfile.open(fileobj=io.BytesIO(source)) as archive:
        env["LEAN_PATH"] = os.pathsep.join((tmp, lean_path))
        check_extraction(archive)
        build_proofs(archive, Path(tmp), env, proofs, select_source=select_source)
        for module in prerequisites:
            source = CASE / "scripts" / f"{module}.lean"
            output = Path(tmp) / f"{module}.olean"
            subprocess.run(["lean", "--root", str(source.parent), "-o", str(output), str(source)],
                           cwd=CASE, env=env, check=True)
        subprocess.run(["lean", str(CASE / "scripts" / check)], cwd=CASE, env=env, check=True)


def dependencies(check):
    """Collect the local targets, upstream modules and ordered replay scripts."""
    targets, proofs = {}, {}
    finished = []
    visiting = set()

    def visit(module):
        if module in finished:
            return
        if module in visiting:
            raise ValueError(f"Cyclic replay import at {module}")
        visiting.add(module)
        source = (CASE / "scripts" / f"{module}.lean").read_text(encoding="utf-8")
        for imported in IMPORT.findall(source):
            if imported.startswith("Upstream"):
                visit(imported)
            elif imported.startswith("Breakdown."):
                proofs[imported.removeprefix("Breakdown.")] = None
            else:
                targets[imported] = None
        visiting.remove(module)
        finished.append(module)

    visit(check)
    return tuple(targets), tuple(proofs), tuple(finished[:-1])


def check_pinned(module):
    targets, proofs, prerequisites = dependencies(module)
    replay(targets, f"{module}.lean", proofs, prerequisites=prerequisites)


def main():
    replay(TARGETS, "UpstreamFieldCheck.lean")
    print("Upstream field and candidate checks passed.")


if __name__ == "__main__":
    main()
