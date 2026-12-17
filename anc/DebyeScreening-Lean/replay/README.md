# Replay

## Sources and tools

The independent test interface is [Challenge.lean.in](Challenge.lean.in).
It sits outside the solution search path during comparison. The joint replay appends [Gas.lean.in](Gas.lean.in) and [Thermo.lean.in](Thermo.lean.in)
to the last reference module. The implementation wrapper, AllBundle.lean,
restates each checked proposition with its proof. No compiled Lean artifacts or
binaries are distributed.

Tested on Linux x86_64 with Python 3, Lean 4.34.1 (commit
5045d0056413266e57c625dcd7c365b10e377c52), Mathlib revision
[d13f23b723b8a846827a245b89c10fc7d3f11612](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612),
and an optional con-leche executable found in the local Linux Lean
4.37.0 toolchain directory (not the compiler for these sources).
The checker is identified by its SHA-256 below. The toolchain
path is not supply-chain authentication. It is not needed for a
Lean-only replay, and no compiler or checker is bundled.

### Preparation

Have a trusted clean checkout of that Mathlib revision and its compiled
cache, with its own transitive packages at their pinned revisions. A
typical preparation with Git, elan and network access, outside the
archive, is:

    git clone https://github.com/leanprover-community/mathlib4.git
    cd mathlib4
    git checkout --detach d13f23b723b8a846827a245b89c10fc7d3f11612
    git rev-parse HEAD
    lake exe cache get
    sha256sum lake-manifest.json
    export MATHLIB="$(pwd)"

Expected manifest SHA-256:
8f67b2cf24143ac091cdb425e886c2164b2fc2d6fbccd6db9454b697f9541a67.
A manifest hash does not authenticate compiled caches. Inspect the
source and trust chain before running third-party code. The goal here
is to rebuild the bundled solution sources, not to bootstrap Lean or Mathlib.

### Local check

From the directory containing verify.py, with the full path of a trusted checker
in CON_LECHE:

    sha256sum -c --quiet SHA256SUMS
    lean --version
    sha256sum "$CON_LECHE"
    python3 verify.py --mathlib "$MATHLIB" --jobs 1 --con-leche "$CON_LECHE"

Tested checker SHA-256:
4f427da707e247bb9fc63e67ec92fdde3dd73a172d3945af84bec56485324f06.
Use fewer jobs on small machines. The Python script checks the source
manifest, compiles in new temporary directories, requests axiom reports
for all three targets and runs con-leche with --olean --compare --verified.
The challenge is compiled only in a separate reference directory with
Mathlib and its dependencies. The reference's three axiom declarations
are intentionally the propositions to be matched. The solution cannot
import the challenge. A successful full run ends with
“Independent kernel comparison passed.” Omitting --con-leche performs
only the Lean build and axiom checks.


The frozen challenge splits at the marked module boundaries to retain numeral and measure instances and proof names. No reference module imports implementation code.

To isolate a single result, append one of the flags below, e.g.:

    python3 verify.py --mathlib "$MATHLIB" --jobs 2 --con-leche "$CON_LECHE" --target screening

| Optional selector | Implementation wrapper | Reference target |
| --- | --- | --- |
| --target screening | ScreeningBundle.lean | AuditDebye.screening |
| --target plasma_decay | PlasmaBundle.lean | AuditDebye.plasma_decay |
| --target thermodynamic | ThermalBundle.lean | AuditDebye.thermodynamic |

Without a selector, the script checks all three together. The wrappers are
alternatives, not simultaneous imports. Each run compiles only the selected
wrapper and its local import closure. In single-target mode only the selected
slot is declared in the last challenge module. No implementation imports
the comparison module or takes its axiom slots as arguments.
No source in the 798-module proof imports the particle addendum or
the wrappers. All three checks intentionally use the same model definitions
in statement and solution. The preliminary syntactic scan knows that
the named method hf.admit in three modules refers to a proved lemma
of DBRatioFocus.lean, not an unsolved goal. The replacement in the scan
does not modify what Lean compiles or what the separate kernel checks.

### Particle comparison setup

For the particle target only, the final comparison module also imports
Mathlib.Analysis.CStarAlgebra.Classes. This selects the same canonical
normed ring instance on the complex numbers as in the proof. The solution
and the three reference texts were not changed. The bundled driver
implements this selection in both joint and particle-only mode.
The import adjustment is made only on the reference side.

### Lean-only rebuild

From this directory, with the same built Mathlib and Lean 4.34.1 on PATH:

    sha256sum -c --quiet SHA256SUMS
    python3 verify.py --mathlib "$MATHLIB" --jobs 1

This compiles the combined proof and checks the three axiom reports.
It does not compile or compare the separate reference propositions.
Only this README and the checksum manifest differ from the archived
replay directory. Proof files, specification files and driver agree
byte for byte. See the accompanying Formal-scope.md.
