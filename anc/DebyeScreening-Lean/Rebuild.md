# Rebuilding the proof supplement

## Which version does what?

1. Lean 4.34.1, Linux x86_64, compiler commit
   5045d0056413266e57c625dcd7c365b10e377c52. Its mathlib4 checkout is
   d13f23b723b8a846827a245b89c10fc7d3f11612.
   Expected lake-manifest.json SHA-256:
   8f67b2cf24143ac091cdb425e886c2164b2fc2d6fbccd6db9454b697f9541a67.
2. The separate optional con-leche executable was located in a Linux
   Lean 4.37.0 toolchain directory. The latter was NOT used to compile
   the proof. The observed executable SHA-256 was
   4f427da707e247bb9fc63e67ec92fdde3dd73a172d3945af84bec56485324f06.
   The [Lean v4.37.0 build configuration](https://github.com/leanprover/lean4/blob/v4.37.0/src/CMakeLists.txt#L1010-L1023)
   names [this checker repository and source revision](https://github.com/leanprover/con-leche/tree/b39985264357084714510fb740b6bb1bd41d1e67).
   The reference describes an upstream build input, not a signature or
   an independently reproduced build of this local binary. We do not
   establish the provenance or public availability of an identical binary.
3. Do not run an unidentified checker to reproduce the core Lean result.
   Start with the standard compiler-only path. No binaries, object files
   or dependency caches are part of this supplement. Review the code before
   running it. Use an isolated machine and a trusted compiler and cache.

## Standard compiler path

From a trusted checkout of the pinned Mathlib revision, run
`lake exe cache get` or build the dependencies from source. Confirm the
revision, manifest and Lean version as in replay/README.md. Make sure
Lean 4.34.1 is on PATH even outside that checkout; with elan one can use
the explicit override below. In the directory containing this note:

    export ELAN_TOOLCHAIN=leanprover/lean4:v4.34.1
    export MATHLIB=/absolute/path/to/pinned/mathlib4
    (cd "$MATHLIB" && git rev-parse HEAD && lake env lean --version && sha256sum lake-manifest.json)
    (cd replay && sha256sum -c --quiet SHA256SUMS)
    (cd replay && python3 verify.py --mathlib "$MATHLIB" --jobs 1)

The last command creates a new temporary build and checks the three axiom
reports. It does not compare independent specifications unless the optional
checker is explicitly passed. Memory and time depend on the cached libraries
and local I/O. Use one job if resources are limited.

### Inspectable alternative without the Python driver

The following Bash recipe exposes the proof-only build with the same cached
dependencies. Build-order.txt is the checked topological order of the 802
modules reachable from AllBundle in the archived build. The other three
Lean files are single-target wrapper alternatives. The recipe does not run
the preliminary source scan or the separate reference comparison. This is
an alternative to the recorded driver, not a claim of another completed run.

    set -euo pipefail
    export ELAN_TOOLCHAIN=leanprover/lean4:v4.34.1
    root="$PWD"
    work="$(mktemp -d)"
    lean --version
    (cd replay && sha256sum -c --quiet SHA256SUMS)
    libs=("$MATHLIB"/.lake/packages/*/.lake/build/lib/lean "$MATHLIB"/.lake/build/lib/lean "$(lean --print-prefix)"/lib/lean)
    export LEAN_PATH="$work:$(IFS=:; printf '%s' "${libs[*]}")"
    export LEAN_NUM_THREADS=1
    cd "$work"
    while IFS= read -r mod; do
        cp "$root/replay/$mod.lean" "$mod.lean"
        lean -j 1 -DElab.async=false -o "$mod.olean" "$mod.lean"
    done < "$root/Build-order.txt"

Check the three axiom reports printed by AllBundle.lean. They should contain
only propext, Classical.choice and Quot.sound. One can then also inspect
#check Debye.screening and #print Debye.ScreeningTarget after importing
DBScreening. The names of the three wrapper theorems are in Formal-scope.md.

## Additional comparison

Only when a trusted compatible checker is available, use the documented
--con-leche option from replay/README.md. The driver builds the solution and
the reference in separate temporary directories, sets distinct search paths,
and invokes --olean --compare --verified for each required constant. The
comparison checks the formal statements chosen by the project. It is not a
second human translation of the model into Lean. The archived run was an
internal check, not independent peer review and not a bootstrap verification
of Lean, its compiled library cache or the separate software.
