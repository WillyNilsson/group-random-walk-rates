# Rates: submission preparation audit

13 December 2026. Project direction: Willy Nilsson. Technical work and this report: ChatGPT/Codex.

## Decision

The focused audit found no counterexample to the stated relative entropy theorem, its quotient corollary, or the visibility argument examined here. It produced a useful new sharpness example: even a centered, finitely supported law whose support generates the group can have a large kernel prime and **zero relative entropy**. Semigroup generation is therefore a substantive hypothesis in the strict-gap direction of Theorem 28. The manuscript already had that hypothesis; the new example strengthens its explanation.

An isolated preparation draft is included. It preserves all theorem numbers, expands the density step in Theorem 32, adds the sharpness example, and clarifies a genuine discrepancy between an arXiv metadata title and the corresponding PDF title. The original source is unchanged outside this candidate.

The packet supports a submission described as **written proofs with Lean-checked finite ingredients and exact finite tests**. It does not support describing the entire growth or entropy classification as formally proved. This distinction is already present in the manuscript and is made explicit in `CLAIMS.md`.

## Source identity and audit limits

The source was fetched from `WillyNilsson/paper-review`, commit `aec8694f601890141c55b430f49daa37ede489eb`, path `papers/Rates/paper.tex`, Git blob `72563e28c21a7791733c5d0b202a46660b6e9172`. It is byte-for-byte identical to `Manuscript/source.tex` in the Rates 1.2 private replay archive:

`d828d99139e45986d481aa9fe2fbe6737ff0795cd359d204c45bcdd27a32d34f`

All original line numbers below refer to that pinned source. The revised preparation source has SHA-256:

`518805ace84c35eecdbb3148531600e14c0edc677c59043657d1696c39dd5d02`

The fresh review reconstructed the relative entropy argument and checked its main failure modes, the quotient argument, the second cubic example, fixed-rank realizations, and the positive-characteristic/visibility argument in Theorem 32. The original classification scaffold and its finite proof components were also examined. Previous review, response, and formal-scope files were consulted; this was not a blinded review. No human mathematical review or complete independent rederivation of every cited algebraic/analytic theorem is claimed.

## 1. Relative entropy: the delicate steps survive the audit

Theorem 28 is at original lines 1016–1061. Write the extension as `1 → M → V → U → 1`, with `M` abelian and the action factoring through a finitely generated abelian group `Q`. The small-prime direction assumes a finite-entropy law whose projection to the free part of `Q` is centered with finite second moment. It does not assume generation. The strict large-prime direction explicitly assumes semigroup generation and dispenses with centering and moment bounds.

### A block record does not need conditional independence

For fixed block length `k`, a section gives a block endpoint as `iota(e)s(u)`. Split the error into its retained part `t` in a finite set and its recorded tail `z`, and record `(u,z)`. The product identity in equation (12) separates the final endpoint into a translated sum of retained errors and an entirely recorded product. The retained errors can depend arbitrarily on their records. The counting argument only needs that each belongs to the fixed finite set.

This avoids a tempting invalid shortcut: treating retained errors as conditionally independent after conditioning on the whole projected path. The proof does not make that shortcut. `BlockCoding.reassemble` formally checks the underlying algebraic reassembly under its explicit commutation hypotheses.

### The two small-prime mechanisms are different

If the multiplier rank is at most two, the centered finite-variance action walk is recurrent on the lattice it generates. Its range has sublinear size in probability. For a fixed record, visits to a site can be summarized by counters for the finitely many retained symbols. The logarithm of the number of possibilities is bounded by the stated sum of logarithms, and then by a term proportional to `δn` plus a constant depending on `δ` times the range. One first takes time to infinity and then lets `δ` decrease to zero.

For rank at least three, a small prime has transcendence degree at most one in characteristic zero or at most two in positive characteristic. The invariance principle supplies a positive-probability confinement event of radius `δ√n`; the field count costs at most `C_T δ²n`. A probability bounded away from zero is sufficient because the finite-entropy endpoint information converges to the entropy rate. The constant may depend on the retained alphabet and fixed block length, so the order of limits matters.

The proof uses the correct order: fix `k` and the finite retained set, take `n → ∞`, then reduce `δ`, then enlarge the retained set so the tail entropy vanishes, and finally take `k → ∞`. It does not require uniform field-count constants over all finite retained sets.

### Prime filtrations and arbitrary modules

For a finitely generated `Z[Q]`-module, Noetherianity gives a finite prime filtration. Each filtration prime contains the annihilator of an appropriate lift of its generator to the original module. The stated elementwise small-prime hypothesis therefore applies to every prime quotient. Merely checking associated primes of an arbitrary, non-finitely-generated module would not justify this step; that is not what the proof does.

For an arbitrary countable module, the retained finite set generates a finitely generated submodule `B`. Apply the already-proved result to the artificial split group `B ⋊ U` with increments `(t_i,u_i)`. Its endpoint entropy and its projected endpoint entropy have the same rate. Subtracting them gives `H(S_n | U_kn) = o(n)`. The full record list determines `U_kn`, so it can only decrease this conditional entropy. This is the step that prevents charging the already-positive quotient entropy a second time.

### Why the strict gap really uses semigroup generation

For a large prime, the paper constructs a dissociated three-dimensional orbit. Semigroup generation supplies positive switch words for the identity and the desired kernel element, with equal lengths after laziness. All revealed data determine the quotient endpoint. The ordered switch estimate therefore gives entropy conditional on that endpoint, not merely positive absolute entropy. Dividing by time gives a strict relative gap. Absolute positivity under group generation would not suffice when the quotient already has positive entropy.

## 2. New centered sharpness example

The added paragraph after Theorem 28 uses `U = F(a,b,c,t)`, `Q = Z³`, and the action map

`a ↦ e₁`, `b ↦ e₂`, `c ↦ e₃`, `t ↦ −2e₁−2e₃`.

Let `M = ⊕_Q F₂` and `V = M ⋊ U`. The uniform law has five steps:

`(0,a)`, `(0,b)`, `(0,c)`, `(0,t)`, `(δ₀,ab⁻¹c)`.

The five action increments sum to zero. The first four steps generate the pure free-group factor, and multiplying the fifth by `C⁻¹BA⁻¹` gives the origin lamp. Conjugation supplies all lamps, so the support generates `V` as a group. The total exponent homomorphism on the free group takes all five support elements to one, so the support does not generate it as a semigroup.

As a `Z[Z³]`-module the lamp group is the Laurent polynomial ring over `F₂`, with annihilator `(2)` for `δ₀`. Its fraction field has transcendence degree three, and its three multiplier variables are multiplicatively independent. Thus the prime is large with `r=d=3`.

The words `a,b,c,t,ab⁻¹c` concatenate without cancellation. Each inverse `b` identifies precisely one three-letter block, and all other letters form singleton blocks. Consequently the quotient endpoint uniquely determines every increment. At time `n`, both endpoint laws have exactly `5^n` equiprobable values:

`H(V_n) = H(U_n) = n log 5`, hence `h_V = h_U = log 5`.

This is a counterexample to replacing semigroup generation by group generation, even while retaining the centering and finite-support assumptions. It is not a counterexample to the theorem as written. The free-group quotient is allowed by Theorem 28's countable-group scope; the example does not assert an amenable version of this sharpness statement.

`Checks/generation.py` independently checks the semidirect arithmetic, the lamp-generation identity, six neighboring conjugates, exact centering, and the exponent obstruction. It exhausts 97,656 codewords of lengths 0 through 7; cardinalities are `1,5,25,125,625,3125,15625,78125`. Negative controls show failure of unique coding without the inverse-letter marker, failure of kernel generation without the lamp, and loss of information when only the acting quotient is retained. The all-length result follows from the written decoder proof, not from this finite enumeration. Another agent independently checked the mathematical construction during this preparation.

Erschler–Frisch already discuss the necessity of semigroup generation in their comparison theorem, Remark 4.3. The new paragraph cites that precedent. No priority claim is made for the general distinction.

## 3. Corollary 29 and the transient cubic example

Corollary 29 occupies original lines 1064–1091. Killing the layers `J ∩ N_i` in descending order applies the relative theorem one abelian layer at a time. The residual image of `J` is central because `[H,J] ⊆ J ∩ N`; its entropy cost is then zero. Entropy losses are nonnegative, so a large-prime layer cannot be canceled by another layer.

For the boundary equivalence, the quotient endpoint is a function of the full endpoint. The Markov property gives `I(X_k;Y_n)=I(Y_k;Y_n)`, and the difference from `I(X_k;X_n)` is conditional information. Equality of entropy rates, Pinsker, and the ability to realize every element at a common lazy time yield agreement of harmonic functions on cosets. The converse uses the finite-alphabet argument followed by entropy-tail lumping. Finite entropy controls that last approximation; total-variation convergence alone without the tail argument would not do so.

The finite-extension paragraph was also checked at the level of its stated group argument. Once the boundary kernel in the normal finite-index subgroup is removed, its center is trivial. The remaining centralizer injects into the finite coset quotient and is finite normal, so its endpoint entropy cost is bounded independently of time. No conflicting dependence on the choice of nilpotent subgroup was found: the conclusion identifies the intrinsic action kernel on bounded harmonic functions.

For the transient 3 by 3 example at original lines 1179–1207, the corner multiplication is `w + a w' + u v'`. Fixing the blocks modulo the corner fixes every cross term. Varying their corners changes the endpoint by a sum of the individual changes multiplied by preceding diagonal products. Thus the retained corner coefficients can depend on the other field variable while still forming a fixed finite set at fixed block length. Transience of the rank-three action quotient is compatible with the `O_T(δ²n)` conditional field count. The exact finite matrix checks pass; the limiting entropy conclusion remains written.

## 4. Theorem 32: density does not supply pure rays inside the group

The dangerous step is at original lines 1163–1165. A dense subgroup need not contain the pure ray elements visible in its algebraic closure. The proof can nevertheless use them as witnesses that an algebraic coordinate function is not identically zero.

For an interval of length `j−i`, the nested commutator of the selected ray witnesses has a nonzero `(i,j)` coordinate. That coordinate is a regular function on `L^(j−i)`. The product of the dense sets `H ∩ L` is dense in this product variety, so some tuple of actual group inputs also makes it nonzero. All closer-to-diagonal coordinates vanish for **every** tuple of unipotent inputs by the commutator length. They therefore need not be imposed as additional equations on the dense subgroup.

The revised draft writes this open-condition argument explicitly. It is a clarification of the existing proof, not a claim that arbitrary dense subgroups contain isolated rays.

The low-rank linear algebra bounds match `RatioRank.full_statement` and `RatioRank.projection`. The positive-characteristic branch remains an algebraic-geometric argument: a two-dimensional generic product with no increase of dimension forces translates to agree, producing a stabilizer coset; over the algebraic closure of a finite field the translating point is torsion. This contradicts the assumed multiplier rank. No counterexample was found in the constant-translate or tied-entry cases examined, but that torus argument is not formalized by the rank files.

The fixed-base-field constructions in Theorem 31 were checked against the available transcendence degree and diagonal rank: independent variables supply the required transcendence degree, a rational prime supplies the characteristic-zero magnitude direction, and unused columns can be filled by independent scalars. The statement assumes a rate already available over the fixed field, which is essential to this construction.

## 5. Executed finite checks and formal evidence

The three archived programs were rerun under `python3 -I -S -B`, each exiting zero and matching its archived stdout exactly.

| Check | Representative coverage | Fresh run |
|---|---|---|
| `verify.py` in Checks | 20,736 signed labeled paths; 1,700 independent-exponent nested commutators; 158,163 collection swaps; 16,384 nonsplit section words; rank and field tests | 5.992 seconds; transcript matched |
| `stress.py` | 29,677 leading slots; 2,507 signed trees; negative conjugation controls; all 46,080 invertible two-by-two matrices over the tested Witt ring, plus 2,000 extra products | 4.259 seconds; transcript matched |
| `blocks.py` | Independent matrix products for the cubic examples; all 2,483,776 ordered pairs from 1,576 finite rank-at-most-two maps; 846,720 control examples when a difference-rank assumption is removed | 4.344 seconds; transcript matched |
| `generation.py` | New centered sharpness example, 97,656 words, group-generation identity, and three negative controls | Passed; exact transcript included |

The seven local Lean modules compiled from their unchanged sources with the pinned toolchain and matching cached Mathlib. `Target.lean` ran successfully. The dependency-commit screen and the axiom-report screen passed for all 79 named declarations, with only `propext`, `Classical.choice`, and `Quot.sound` reported. A fresh kernel replay of the complete `Target` import graph then exited zero: 202.335 seconds including target compilation, with peak child resident memory of 2,474,224 KB. `Evidence/lean-kernel.json` records those measurements; the successful checker emitted no stdout or stderr, so its raw log is empty. The source screen's five negative controls passed. No source screen, archived log, or theorem-name match is being substituted for a kernel replay.

The final PDF was compiled with Tectonic from the revised source. It has 36 pages. Page layout was inspected across a contact sheet, with full-size inspection of the changed sections and final bibliography. The final build has no overfull boxes or unresolved references; one underfull bibliography line remains. The page break no longer leaves two bibliography items alone on an extra page.

## 6. Literature and submission issues

The novelty check concentrated on the closest cited primary sources, not an exhaustive search of all theses and unpublished work.

- [Erschler–Frisch, arXiv:2206.11111v3](https://arxiv.org/abs/2206.11111v3): the metadata title is *Poisson boundary of group extensions*, while the [v3 PDF](https://arxiv.org/pdf/2206.11111v3) is titled *Poisson boundary of nilpotent-by-abelian groups*. The original bibliography followed the PDF. The revision records both titles and keeps the v3 numbering, including Remark 4.3. This prevents a title/identifier mismatch from masquerading as a nonexistent citation.
- [Erschler–Frisch–Rychnovsky, arXiv:2305.13231](https://arxiv.org/abs/2305.13231): the primary source formulates the spaced-polynomial issue relevant to the boundary criterion. The manuscript already distinguishes its height/spacing input and the extension of the boundary result. This audit does not establish priority for the companion height theorem or for every resulting classification claim.
- [Jacoboni, *Metabelian groups with large return probability*, AIF 69 (2019), DOI 10.5802/aif.3291](https://www.numdam.org/articles/10.5802/aif.3291/): the paper gives important earlier bounds, including split torsion cases and a nonsplit result under an additional nice-section condition. The Rates discussion identifies the relevant differences. The full 2017 thesis could not be retrieved in this audit, so no assertion is made that its entire scope has been excluded from the novelty comparison.

Before an exclusive priority assertion, the remaining useful step is a complete comparison against the thesis and other directly relevant unpublished results. This does not invalidate the written proof; it limits what this audit can certify about originality. The candidate itself makes no new exclusive priority claim for the added example.

The practical submission issue is the breadth of the formal claim. The top-level `certxiv.json` declares one read-only finite-check wrapper and the `Proof` Lean project. `CLAIMS.md` supplies the exact statement map. The packet should be reviewed and described at that scope even if an automated service successfully builds the Lean ingredients. The service has not been run on this private candidate, and no submission or upstream change was made during this audit.

## Changes actually made

1. Added the centered five-step sharpness example and complete written proof after Theorem 28.
2. Expanded Theorem 32's density argument to identify the nonzero regular function and the universally vanishing lower gaps.
3. Recorded both Erschler–Frisch titles against the same correct versioned identifier.
4. Tightened bibliography item spacing to keep the compiled manuscript at 36 pages.
5. Added a new exact finite check, a read-only replay wrapper, an exact claim map, a submission configuration, fresh evidence, and file hashes.

No theorem statement, existing proof module, or upstream repository content was changed by these edits.
