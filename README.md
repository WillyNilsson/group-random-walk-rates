# Rates 1.4: correction of the relative entropy statement

**Return probabilities and Følner functions of linear and metabelian groups**

13 December 2026. Project direction: Willy Nilsson. Technical work, manuscript preparation and verification: ChatGPT/Codex. Claude's contributions to earlier drafts remain acknowledged in the manuscript.

The version-1 paper is [certXiv:2612.00068](https://certxiv.org/abs/certxiv:2612.00068). This package prepares a material correction to its general relative entropy theorem. The public review correctly observed that an action factorization U → Q need not be onto, allowing module primes arising from directions inaccessible to the walk. **Theorem 28 now requires U ↠ Q.** It also includes the counterexample and a direct proof of its zero entropy rate. Corollary 29 already uses the canonical quotient Q=H/N, and the revised proof checks surjectivity at every stage.

`Manuscript/source.tex` and `Manuscript/source.pdf` contain revision 1.4. `REVIEW_RESPONSE.md` explains the mathematical repair and the other public review points. `AUDIT.md` acknowledges the earlier missed hypothesis, reconstructs the corrected argument and states the limits of the checks. `CLAIMS.md` gives fully qualified formal names and the remaining written steps. `references.bib` matches the manuscript's bibliography. The complete classification and entropy theorems remain written proofs.

## Verification

The seven finite ingredient modules, Target audit wrapper, build configuration, pinned dependencies and four exact finite programs are unchanged from the published snapshot. Their archived source build, 79 axiom reports and complete fresh Target replay remain applicable to those exact bytes. The local fresh replay took 202.335 seconds including target compilation, with peak child RSS 2,474,224 KiB, and exited zero. Only `propext`, `Classical.choice` and `Quot.sound` occur in the audited reports. No new Lean run is presented as evidence for the prose correction.

The 1.4 package's finite replay, PDF build, source comparison and bibliography check have their own record in `Evidence/revision-1.4-checks.json`. Neither finite enumeration nor the finite Lean statements prove the infinite entropy counterexample or the corrected general theorem. Those proofs are written explicitly. No human expert verification is claimed.

## Read-only finite replay

From this directory, using standard-library Python:

```bash
python3 -I -S -B verify.py
```

This wrapper checks `SHA256SUMS`, executes the four exact finite programs under `Checks`, compares their output with the archived transcripts, and runs a supplementary Lean source and version-pin screen. It does not write files, install dependencies or access the network. The source screen is not a kernel replay. `certxiv.json` declares this wrapper with a 180-second limit and separately declares the Lean project at `Proof`.

## Lean reproduction

The project pins `leanprover/lean4:v4.33.1` and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. Populate dependencies using the supplied Lake lockfile, then run:

```bash
cd Proof
LEAN_NUM_THREADS=1 lake build
LEAN_NUM_THREADS=1 lake env lean -o .lake/build/lib/lean/Target.olean Target.lean > /tmp/rates-target.log
python3 -I -S -B check.py --check-deps --report /tmp/rates-target.log
LEAN_NUM_THREADS=1 lake env leanchecker --fresh Target
```

`Target.lean` imports every local module, so one fresh replay checks the complete local import graph. The original `Proof/replay.sh` also remains available; it separately replays each ingredient and repeats dependency work. The recorded local audit used pinned compiled Mathlib dependencies and freshly kernel-checked their imported declaration graph.

## PDF reproduction

```bash
cd Manuscript
tectonic -X compile --untrusted source.tex
```

The bibliography is written directly in the TeX source; the matching root `references.bib` supports citation indexing. PDF output bytes can depend on the compiler and fonts, so the manuscript source identity is recorded separately.

## Provenance and status

The exact published base is [commit c8801028](https://github.com/WillyNilsson/group-random-walk-rates/tree/c8801028904101a992f37831d1b07d9529811a7e), tree `82cb9bd10eec3d85be51e9bc852077ea3eb4ffb4`. Its manuscript SHA-256 is `518805ace84c35eecdbb3148531600e14c0edc677c59043657d1696c39dd5d02`. The revised manuscript SHA-256 is `3f5d2e2e9bb594eae7c337fccb93ff24587e6a39e79947a3f74bbe4570e4f824`. `Evidence/revision-1.4.json` records the source comparison and unchanged formal inputs; `SHA256SUMS` covers the current package.

This folder prepares the next revision of the published paper. It does not itself assert a venue decision or a new venue replay for revision 1.4.
