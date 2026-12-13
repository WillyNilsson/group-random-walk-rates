# Rates 1.3: exact claim and verification map

Prepared 13 December 2026. Project direction: Willy Nilsson. Technical work, manuscript preparation, and this audit: ChatGPT/Codex. This is a private submission candidate; no external certification or acceptance is claimed.

## Scope of the formal evidence

The seven Lean modules prove finite ingredients with explicit hypotheses. **They do not formalize the paper's main growth classification, the relative entropy theorem, the Poisson boundary classification, or the new infinite sharpness example.** The field estimates, algebraic group instantiations, limit arguments, recurrence, invariance principle, and entropy arguments are written mathematics.

The candidate retains Lean `leanprover/lean4:v4.33.1` and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. The seven proof modules are unchanged from Rates 1.2. `Target.lean` prints the actual definitions, theorem types, and axiom dependencies of 79 declarations. `Proof/check.py` checks this report and rejects axioms outside `propext`, `Classical.choice`, and `Quot.sound`; its text screen is supplementary and is not a kernel.

| Paper claim | Exact executable/formal component | Assumptions and remaining written steps |
|---|---|---|
| Lemma 6, ordered choices and a Følner lower bound | `OrderedProducts.full_statement`, `Proof/OrderedProducts.lean` | Finite group products, explicit short words, a finite boundary hypothesis, and a multiplicity bound are inputs. Taking an infimum over Følner sets and constructing the matrix-group inputs remain written. |
| Lemma 11, weighted collection | `WeightedCollection.full_statement`, `Proof/WeightedCollection.lean` | A monoid alphabet, positive weights, ordered keys, and an equal-valued swap correction are supplied. The theorem supplies a sorted equal-valued word and simultaneous weight-count bounds. The matrix alphabet and its estimates are instantiated in prose. |
| Lemmas 13–14, bracket expansion and sorted residuals | `LeadingBrackets.expansion` in `Residual.lean`; `LeadingBrackets.Regime.full_statement` in `SortedResidual.lean`; supporting `LeadingBrackets.lean` | Tree bookkeeping, exact minimum-weight sublists, central retained factors, and residual counts are formal. Centrality, maximal-rate marking, vanishing of heavier marked letters, and matrix interpretation are hypotheses to be justified in the paper. |
| Block product identity in Theorem 28 | `BlockCoding.reassemble`, `same_record`, `concatenate`, `one_more` | The code provides records, lifts, additive errors, and a commutation rule. It proves exact algebraic identities, without assuming a splitting. |
| Finite endpoint bounds and recurrent counter cost | `BlockCoding.endpoint_bound`, `fibre_bound`, `counter_image`, `log_cost` | Finite parametrizations and cardinality bounds are formal. Recurrence, the number of visited sites, entropy convergence, probability of confinement, prime filtration, and the arbitrary-module conditioning argument are written. |
| Theorem 28 relative entropy identity and strict gap | The preceding block lemmas support it; there is no Lean theorem with the complete statement | Both entropy-rate conclusions remain written. Semigroup generation is required only in the strict-gap direction, as stated in the paper. |
| New centered semigroup-generation example after Theorem 28 | `Checks/generation.py` | Exact kernel generation, action centering, and 97,656 finite codewords are checked. The unique-decoding argument for all lengths, the identification of the annihilator, and the entropy-rate conclusion are proved in prose. |
| Corollary 29, quotients preserving all bounded harmonic functions | No whole-statement Lean target | Filtration, conditional information identities, Pinsker, finite-extension centralizer reasoning, and harmonic-function conclusions are written. |
| Linear algebra in Theorem 32 | `RatioRank.full_statement`, `RatioRank.projection` | The first theorem gives the general `kn + 1` rank bound from individual/difference rank bounds and zero common kernel. The second gives the quotient projection estimate. The algebraic torus argument, transcendence-degree interpretation, density/visibility step, and equality constructions are written. |
| The second cubic example's corner formula | `BlockCoding.upper_corner`; independent full-matrix multiplication in `Checks/blocks.py` | The Lean statement uses the triangular multiplication formula as its coordinate operation. The Python check uses separate full-matrix arithmetic. Zero entropy and the return/Følner rates remain written. |
| Theorems 1, 3, 4 and the full rates classification | The finite ingredients above plus `Checks/verify.py` and `stress.py` | No end-to-end formal certificate. Exact finite tests can expose implementation or example errors; they cannot establish universal asymptotic claims. |

## Finite programs and negative controls

The three original programs were rerun with isolated standard-library Python. Their outputs exactly match the archived 1.2 transcripts. They test signed ordered products, bracket expansion and conjugations, weighted collection, nonsplit section words, corner identities, finite rank configurations, and a mixed-characteristic Witt-vector representation. The new program independently checks the centered five-step example, exhausts lengths 0 through 7, and includes controls demonstrating failure when the inverse-letter marker or lamp generator is removed, and when only the acting quotient is retained.

`verify.py` is a read-only wrapper. It checks all manifest hashes, runs those four programs, compares their outputs with the audited transcripts, and runs the supplementary Lean source/pin screen. It does not initiate a network request or install dependencies. `certxiv.json` separately declares the Lean project at `Proof`.

## Accurate submission language

Suggested verification description:

> Written proofs of the classification and entropy results, with Lean-checked finite counting, collection, residual, block-coding, and rank ingredients, and reproducible exact finite tests. The complete classification and entropy theorems are not formalized in Lean.

The presence of the Lean directory should not be used to call the complete paper a fully kernel-certified solution. No claim is made here about the certification tier an external service will assign.
