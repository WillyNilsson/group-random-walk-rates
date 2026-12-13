# Rates 1.5: precise relative-entropy scope and conditioning

**Return probabilities and Følner functions of linear and metabelian groups**

13 December 2026. Project direction: Willy Nilsson. Technical work, manuscript preparation and verification: ChatGPT/Codex. Claude's contributions to earlier drafts remain acknowledged in the manuscript.

The preceding manuscript 1.4 was published as [certXiv:2612.00068v2](https://certxiv.org/abs/certxiv:2612.00068v2), at [commit 4678e5bf](https://github.com/WillyNilsson/group-random-walk-rates/tree/4678e5bfd09994732357a0bfcc5a8cda7cb3b6a9). It repaired the earlier accessibility defect by requiring U ↠ Q. **Theorem 28 also requires Q to be finitely generated abelian.** Revision 1.5 corrects the abstract's omission of that essential restriction and makes the strict relative-entropy estimate explicit. The body theorem retains its stated hypotheses and conclusion. Corollary 29 uses the canonical quotient Q=H/N; the previous checks of its surviving surjections and the later actual-image applications remain unchanged.

`Manuscript/source.tex` and `Manuscript/source.pdf` contain revision 1.5. `REVIEW_RESPONSE.md` addresses the public v2 review and preserves the earlier v1 response. `AUDIT.md` acknowledges the earlier missed hypothesis and the later abstract omission, reconstructs the relative conditioning and states the review limits. `CLAIMS.md` gives fully qualified formal names and the remaining written steps. `references.bib` is unchanged and matches the manuscript's bibliography. The complete classification and entropy theorems remain written proofs.

## Verification

The seven finite ingredient modules, Target audit wrapper, build configuration, pinned dependencies and four exact finite programs are unchanged from the published snapshot. Their archived source build, 79 axiom reports and complete fresh Target replay remain applicable to those exact bytes. The local fresh replay took 202.335 seconds including target compilation, with peak child RSS 2,474,224 KiB, and exited zero. Only `propext`, `Classical.choice` and `Quot.sound` occur in the audited reports. No new Lean run is presented as evidence for the prose correction.

The 1.4 package's finite replay, PDF build, source comparison and bibliography check retain their original record in `Evidence/revision-1.4-checks.json`. Revision 1.5 has a new PDF/source check in `Evidence/revision-1.5-checks.json`, with all thirteen formal/build inputs, all four finite programs and the wrapper unchanged. No new Lean or finite-program execution is claimed for this prose revision. The 216-choice illustration checks row inequalities and multiplicities: its fibres 42, 18 and 14 give a negative final numerical lower bound, so it supplies no positive asymptotic witness. Neither finite enumeration nor the finite Lean statements establish the infinite entropy or classification theorems. No human expert verification is claimed.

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

The initial v1 finite-proof base is [commit c8801028](https://github.com/WillyNilsson/group-random-walk-rates/tree/c8801028904101a992f37831d1b07d9529811a7e); it contained manuscript 1.3, before the onto-action correction. The immediate v2 baseline for this revision is [commit 4678e5bf](https://github.com/WillyNilsson/group-random-walk-rates/tree/4678e5bfd09994732357a0bfcc5a8cda7cb3b6a9), tree `038c4971d3d16eb6f0e1de394eb99621cd17175f`, containing manuscript 1.4 with source SHA-256 `3f5d2e2e9bb594eae7c337fccb93ff24587e6a39e79947a3f74bbe4570e4f824`. The inherited metadata reference to c880 identifies that initial finite-proof base, not the current manuscript. `Evidence/revision-1.5-baseline.json` binds all 55 immediate-baseline blobs and the unchanged inputs. `SHA256SUMS` identifies the present manuscript 1.5 package without a circular claim about its own future Git commit.

`Evidence/venue-v2-record.json` records the observed Python TCB-2 replay of v2 at 4678e5bf and the earlier finite-ingredient Lean replay at c880. The supported source-commit field and the new version's own job will identify the next submitted revision. A prior finite-ingredient kernel run does not certify the full written classification.
