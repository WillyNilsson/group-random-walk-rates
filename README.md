# Rates 1.3: private submission candidate

**Return probabilities and Følner functions of linear and metabelian groups**

13 December 2026. Project direction: Willy Nilsson. Technical work, manuscript preparation, and audit: ChatGPT/Codex. Claude's contributions to earlier drafts remain acknowledged in the manuscript. This package has not been submitted to or assessed by certXiv.

## What is ready

`Manuscript/source.pdf` is the revised 36-page draft; `Manuscript/source.tex` is its source. The draft adds a centered, finite-support sharpness example for the generation hypothesis in Theorem 28, explains the density step in Theorem 32 more explicitly, and records the two titles attached to the same Erschler–Frisch arXiv version. All theorem numbers and existing theorem statements are preserved. No upstream repository content was modified during this preparation.

`AUDIT.md` gives the mathematical reconstruction, remaining scope limits, exact source identities, literature findings, and changes. `CLAIMS.md` maps each formal target to the manuscript and states which parts remain written proofs.

## Observed verification

- All four exact finite Python programs passed. The three original programs matched their archived outputs byte-for-byte; the new example passed 97,656 exhaustive word checks and its negative controls.
- All seven local Lean modules compiled using Lean 4.33.1 and the pinned Mathlib commit. The 79 printed axiom reports passed the checker, with only `propext`, `Classical.choice`, and `Quot.sound` reported.
- A single fresh `leanchecker --fresh Target` replay covering all seven modules and their transitive imports exited zero. The measured run took 202.335 seconds including target compilation, with peak child resident memory of 2,474,224 KB. Its raw stdout/stderr log is empty because successful replay was silent; the result is in `Evidence/lean-kernel.json`.
- The final PDF compiled successfully and was visually checked, including the added example, changed proof paragraph, and final bibliography. One underfull bibliography line remains; there are no overfull boxes or unresolved references.

**Scope:** the complete growth classification and entropy theorems remain written proofs. The Lean files prove finite supporting ingredients. The new infinite sharpness example has a written proof and independent exact finite checks, not a Lean theorem. No human expert verification is claimed.

## Read-only finite replay

From this directory, with standard-library Python 3:

```bash
python3 -I -S -B verify.py
```

The wrapper checks `SHA256SUMS`, runs the four programs under `Checks`, compares their output with `Evidence`, and applies the supplementary Lean source and version-pin screen. It does not write files, install dependencies, or access the network. A failure exits nonzero. Its successful result does not certify the infinite mathematical claims.

`certxiv.json` declares this wrapper with a 180-second limit and separately declares the Lean project at `Proof`. It uses one check entry and one Lean path. No certification tier is claimed.

## Lean replay

The project pins `leanprover/lean4:v4.33.1` and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. Dependencies must first be populated in the ordinary Lake manner, using the supplied lockfile. On a populated matching project:

```bash
cd Proof
LEAN_NUM_THREADS=1 lake build
LEAN_NUM_THREADS=1 lake env lean -o .lake/build/lib/lean/Target.olean Target.lean > /tmp/rates-target.log
python3 -I -S -B check.py --check-deps --report /tmp/rates-target.log
LEAN_NUM_THREADS=1 lake env leanchecker --fresh Target
```

`Target.lean` imports every local module, so this one fresh replay checks the complete local import graph without launching a separate environment for each module. The original `Proof/replay.sh` also remains available; it performs a fresh replay for each of the seven modules separately and repeats dependency work. Mathlib source was not rebuilt from scratch in this audit: the pinned compiled dependencies were used and their import graph was freshly kernel-checked.

## PDF build

Use the standard packages named in the source and either XeLaTeX, run enough times for references to stabilize, or Tectonic:

```bash
cd Manuscript
tectonic -X compile --untrusted source.tex
```

The supplied PDF was made with Tectonic. PDF metadata, fonts, and compiler versions can change output bytes, so exact source identity is recorded separately from the PDF hash.

## Source provenance

The base manuscript is `papers/Rates/paper.tex` at commit `aec8694f601890141c55b430f49daa37ede489eb` in `WillyNilsson/paper-review`, byte-identical to the Rates 1.2 replay archive. Its SHA-256 is `d828d99139e45986d481aa9fe2fbe6737ff0795cd359d204c45bcdd27a32d34f`. The revised source SHA-256 is `518805ace84c35eecdbb3148531600e14c0edc677c59043657d1696c39dd5d02`. Current files and evidence are covered by `SHA256SUMS`. The package excludes build directories, caches, symlinks, and external dependencies.
