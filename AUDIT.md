# Rates: submission preparation audit

13 December 2026. Project direction: Willy Nilsson. Technical work and this report: ChatGPT/Codex.

## Revision 1.5: public v2 follow-up

The public v2 review correctly identified an essential omission from the abstract: the acting quotient Q must be **finitely generated** abelian. That hypothesis already appeared in the body theorem. Manuscript 1.5 restores it in the abstract. It does not extend the theorem to a general countable acting quotient under an unspecified proper-length moment convention. The review's locally finite quotient example therefore marks a real boundary of the statement.

The strictness proof now identifies its revealed block record D_n. It fixes every block label, cube choice and residual outcome, but no fair e/b switch bit. Since b lies in the extension kernel, D_n fixes the entire quotient endpoint Y_an. Conditional switch independence remains intact; moving the switches to the left only uses the fixed conjugation action on the abelian kernel. Hence H(X_an|Y_an) ≥ H(X_an|D_n) = E F(A_n). The existing averaged pair-loss calculation gives a positive linear lower bound. That calculation averages the cube outcomes; it is not asserted pointwise after they are fixed. Dividing by time and undoing lazification proves a strict relative gap without first assuming the quotient entropy is zero.

A second AI agent checked this conditioning route for an obvious structural gap, without rebuilding proofs or rereading the entire classification. The source review found no new hypothesis needed beyond the body theorem's existing assumptions. This is a bounded mathematical clarification, not a new whole-paper independent verification.

The finite 216-choice illustration is now explicitly labeled as an identity/multiplicity check: fibres 42, 18 and 14 make its final numerical lower bound negative. The historical comparison now states the finite-support generating-law scope of the alex/rank references, checked in the cited primary abstracts. Other literature access limitations remain unchanged. `Evidence/PRIMARY_SOURCE_FOLLOWUP_1.5.md` records this limited source check.

## Decision and correction

The public certXiv review of version 1 found a real counterexample to the literal strict direction of Theorem 28: the action factorization U → Q was allowed to have proper image. This audit's earlier statement that no counterexample had been found missed that hypothesis gap. The correction is to require U ↠ Q, or first replace Q by the image and recompute the module-prime test over its group ring.

Revision 1.4 makes that hypothesis explicit, gives the review's counterexample with a complete elementary entropy-rate proof, and explains exactly where surjectivity supplies accessible directions in the strictness argument. Corollary 29 already uses Q=H/N; the revised proof checks that the canonical surjection survives every intermediate quotient. The centered five-step example from revision 1.3 concerns a separate issue: group generation cannot replace semigroup generation, even when U ↠ Q.

The full classification, relative entropy theorem and quotient criterion are written mathematics. The seven unchanged Lean modules prove finite supporting ingredients. Their successful source build, 79 axiom reports and complete Target fresh kernel replay do not establish the corrected infinite theorem. There is no claim of human mathematical verification or exhaustive priority checking.

## Source identity and audit limits

The initial v1 finite-proof base is [commit c8801028](https://github.com/WillyNilsson/group-random-walk-rates/tree/c8801028904101a992f37831d1b07d9529811a7e), which contained preparation manuscript 1.3. The immediate public baseline is manuscript 1.4 at [commit 4678e5bf](https://github.com/WillyNilsson/group-random-walk-rates/tree/4678e5bfd09994732357a0bfcc5a8cda7cb3b6a9), tree `038c4971d3d16eb6f0e1de394eb99621cd17175f`, published as certXiv:2612.00068v2. Its TeX SHA-256 is `3f5d2e2e9bb594eae7c337fccb93ff24587e6a39e79947a3f74bbe4570e4f824`. The inherited c880 metadata note refers to the initial finite-proof base, not this manuscript. `Evidence/revision-1.5-baseline.json` records the immediate baseline and all unchanged proof/check inputs; `SHA256SUMS` binds the present manuscript 1.5. A new publication's supported source-commit field and version-specific job must bind the actual new commit. No hash of a future commit is embedded into its own source.

Historical line references below refer to `papers/Rates/paper.tex` at private review commit `aec8694f601890141c55b430f49daa37ede489eb`, Git blob `72563e28c21a7791733c5d0b202a46660b6e9172`, source SHA-256 `d828d99139e45986d481aa9fe2fbe6737ff0795cd359d204c45bcdd27a32d34f`. That source is byte-identical to the Rates 1.2 replay archive. These references identify the earlier reconstruction rather than the present page layout.

The focused review examined the relative entropy argument, quotient criterion, second cubic example, fixed-rank realizations, positive-characteristic argument and visibility step. Previous review, response and formal-scope files were consulted. This was not a blinded review or a complete independent derivation of every cited result. The public review supplied the material correction documented here; its private coaching material is not part of this package.

## 1. Relative entropy: corrected action hypothesis and written argument

The corrected setup is `1 → M → V → U → 1`, with M abelian, U ↠ Q and Q finitely generated abelian. The small-prime direction assumes finite entropy and a projection centered with finite second moment in Q. It needs no generation. The strict large-prime direction assumes finite entropy and semigroup generation, without a moment or centering condition.

Without surjectivity, take U=1, Q=Z³ and V=M=F₂[Z³] additively. Q acts by shifts, but its pullback along U→Q is the trivial conjugation action. The monomial 1 has annihilator (2) in Z[Q], so the fictitious quotient contributes a large prime with r=d=3. Enumerate the monomial basis eᵢ and put μ(eᵢ)=2⁻ⁱ. This symmetric law generates V as a semigroup and has entropy 2 log 2, while its projected increments vanish. Retaining the first m lamp bits and recording only the remaining increments gives

`H(Vₙ) ≤ m log 2 + n H(Zₘ)`,

where `H(Zₘ) = −(1−2⁻ᵐ) log(1−2⁻ᵐ) + (m+2)2⁻ᵐ log 2 → 0`. First n→∞ and then m→∞ proves h_V=h_U=0. Computing over the corrected image Q=0 removes the spurious rank-three prime.

The repaired strictness proof lifts a finite generating set and the dissociated multiplier directions of Q to V, along with the kernel element b. They lie in a finitely generated subgroup mapping onto Q; its cyclic module generated by b has the same annihilator. The algebraic orbit construction therefore applies even for countable V. Semigroup generation then realizes the required elements by positive support words in the original walk. The conditional switch argument is applied to that walk. No passage from a subgroup's absolute non-Liouville property to arbitrary ambient laws is assumed.

The following reconstruction concerns the remaining written steps under this corrected setup.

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

## 2. Centered sharpness example from revision 1.3

The added paragraph after Theorem 28 uses `U = F(a,b,c,t)`, `Q = Z³`, and the action map

`a ↦ e₁`, `b ↦ e₂`, `c ↦ e₃`, `t ↦ −2e₁−2e₃`.

Let `M = ⊕_Q F₂` and `V = M ⋊ U`. The uniform law has five steps:

`(0,a)`, `(0,b)`, `(0,c)`, `(0,t)`, `(δ₀,ab⁻¹c)`.

The five action increments sum to zero. The first four steps generate the pure free-group factor, and multiplying the fifth by `C⁻¹BA⁻¹` gives the origin lamp. Conjugation supplies all lamps, so the support generates `V` as a group. The total exponent homomorphism on the free group takes all five support elements to one, so the support does not generate it as a semigroup.

As a `Z[Z³]`-module the lamp group is the Laurent polynomial ring over `F₂`, with annihilator `(2)` for `δ₀`. Its fraction field has transcendence degree three, and its three multiplier variables are multiplicatively independent. Thus the prime is large with `r=d=3`.

The words `a,b,c,t,ab⁻¹c` concatenate without cancellation. Each inverse `b` identifies precisely one three-letter block, and all other letters form singleton blocks. Consequently the quotient endpoint uniquely determines every increment. At time `n`, both endpoint laws have exactly `5^n` equiprobable values:

`H(V_n) = H(U_n) = n log 5`, hence `h_V = h_U = log 5`.

This is a counterexample to replacing semigroup generation by group generation, even while retaining the centering and finite-support assumptions. It is not a counterexample to the corrected theorem, because that theorem retains semigroup generation in its strict direction. The free-group quotient is allowed by Theorem 28's countable-group scope; the example does not assert an amenable version of this sharpness statement.

`Checks/generation.py` independently checks the semidirect arithmetic, the lamp-generation identity, six neighboring conjugates, exact centering, and the exponent obstruction. It exhausts 97,656 codewords of lengths 0 through 7; cardinalities are `1,5,25,125,625,3125,15625,78125`. Negative controls show failure of unique coding without the inverse-letter marker, failure of kernel generation without the lamp, and loss of information when only the acting quotient is retained. The all-length result follows from the written decoder proof, not from this finite enumeration. Another agent independently checked the mathematical construction during this preparation.

Erschler–Frisch already discuss the necessity of semigroup generation in their comparison theorem, Remark 4.3. The new paragraph cites that precedent. No priority claim is made for the general distinction.

## 3. Corollary 29 and the transient cubic example

Corollary 29 occupies original lines 1064–1091. Killing the layers `J ∩ N_i` in descending order applies the relative theorem one abelian layer at a time. Each killed subgroup lies in N, so every intermediate quotient continues to map onto Q=H/N. The final central residual uses the trivial acting quotient, also surjectively. The residual image of `J` is central because `[H,J] ⊆ J ∩ N`; its entropy cost is then zero. Entropy losses are nonnegative, so a large-prime layer cannot be canceled by another layer.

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

The 1.3 PDF was compiled and inspected during the earlier preparation. Revision 1.4 is rebuilt from its changed source; its separate PDF and package checks are recorded in `Evidence/revision-1.4-checks.json`. The historical Lean and exact-check evidence above is retained with its original scope.

## 6. Literature and submission issues

The novelty check concentrated on the closest cited primary sources, not an exhaustive search of all theses and unpublished work.

- [Erschler–Frisch, arXiv:2206.11111v3](https://arxiv.org/abs/2206.11111v3): the metadata title is *Poisson boundary of group extensions*, while the [v3 PDF](https://arxiv.org/pdf/2206.11111v3) is titled *Poisson boundary of nilpotent-by-abelian groups*. The original bibliography followed the PDF. The revision records both titles and keeps the v3 numbering, including Remark 4.3. This prevents a title/identifier mismatch from masquerading as a nonexistent citation.
- [Erschler–Frisch–Rychnovsky, arXiv:2305.13231](https://arxiv.org/abs/2305.13231): the primary source formulates the spaced-polynomial issue relevant to the boundary criterion. The manuscript already distinguishes its height/spacing input and the extension of the boundary result. This audit does not establish priority for the companion height theorem or for every resulting classification claim.
- [Jacoboni, *Metabelian groups with large return probability*, AIF 69 (2019), DOI 10.5802/aif.3291](https://www.numdam.org/articles/10.5802/aif.3291/): the paper gives important earlier bounds, including split torsion cases and a nonsplit result under an additional nice-section condition. The Rates discussion identifies the relevant differences. The full 2017 thesis could not be retrieved in this audit, so no assertion is made that its entire scope has been excluded from the novelty comparison.

The full thesis and all directly relevant unpublished work have not been compared. This audit therefore does not establish exclusive priority. The manuscript attributes the cubic criterion to the explicit Erschler–Frisch conjecture, whose wording is checked in `Evidence/CITATION_REVIEW.md`; that source match is distinct from a priority search.

The top-level `certxiv.json` declares one read-only finite-check wrapper and the `Proof` Lean project. `CLAIMS.md` identifies the exact statements and unformalized steps. Revision 1.4 preserves every proof, build and finite-check source from the published version; the changed conclusion is in the written theorem and its explanation. Venue acceptance or replay of this revision is not asserted here.

## Changes in revision 1.4

1. Required U ↠ Q in Theorem 28 and made both law classes explicit.
2. Added the inaccessible-action counterexample and its complete tail-entropy proof; credited the public version-1 review.
3. Explained accessible directions, the countable-group reduction, and the surviving surjections in Corollary 29 and the ratio applications.
4. Specified return-law, realization-domain and harmonic-function hypotheses in the abstract.
5. Removed the unsupported contextual `gp` citation, clarified the remaining `jk` comparison, supplied a matching bibliography file, and linked the published spacing companion and public Stability repository.
6. Replaced the earlier audit's incorrect no-counterexample conclusion and removed author-directed review language. Fully qualified the claim-map declaration names.

No Lean source, dependency pin, exact finite program or formal theorem statement changed in this revision.


## Checks for revision 1.5

The existing thirteen proof/build files, all four finite programs, root wrapper and venue configuration remain byte-for-byte unchanged. Their historical transcripts are retained. The revised PDF is rebuilt and affected pages inspected; source hashes, bibliography keys, preserved mathematical theorem statements and upload serialization are checked separately in `Evidence/revision-1.5-checks.json`. No new Lean or exact finite-program run is claimed for this prose revision.
