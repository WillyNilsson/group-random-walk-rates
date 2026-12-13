# Response to the public review of certXiv:2612.00068 v1

13 December 2026. Revision 1.4. Willy Nilsson directed the work; ChatGPT/Codex prepared this correction. This response addresses the public review, not private coaching material. The revised manuscript and proof scope are independently inspectable.

## Material correction: the acting quotient

The review's counterexample is correct. The former setup merely required the action of U on the abelian kernel M to factor through a finitely generated abelian Q. When U → Q has proper image, primes computed over Z[Q] can reflect multiplier directions that the walk cannot reach. Consequently the strict conclusion of Theorem 28 was false under its literal hypotheses.

The revised setup requires a **surjection U ↠ Q**. An equivalent convention starts with an arbitrary factorization, replaces Q by the image of U, and recomputes the module-prime condition over that image's group ring. The strict proof now identifies where onto-ness is used: it lifts the dissociated multiplier directions and a finite generating set of Q into the extension. Together with the relevant kernel element, these lifts lie in a finitely generated subgroup mapping onto Q. This justifies using the algebraic orbit construction although the extension itself is only countable. Semigroup generation supplies the positive support words used in the original walk's conditional switch argument.

The revised manuscript includes the review's example U=1, Q=Z³, V=M=F₂[Z³] and the basis law μ(eᵢ)=2⁻ⁱ. It proves h_V=0 without appealing to a broad boundary theorem: retaining the first m basis coordinates costs at most m log 2, while the entropy per step of the remaining record tends to zero as m→∞. Thus the original hypothesis fails even for a symmetric, semigroup-generating, finite-entropy law with a centered zero projection.

The principal application, Corollary 29, retains its intended scope. Its Q is H/N, so the initial map is canonical and onto. Every intermediate subgroup removed in the layer argument is contained in N; the resulting quotient therefore still maps onto Q. The final central residual uses the trivial quotient. The revised proof spells out these facts. The later layer and corner applications use the actual image of the relevant ratio homomorphism.

## Law classes and scope

The abstract now states symmetry, support generation and finite second moment for the return estimates. Its rate-versus-boundary realization sentence identifies finitely generated amenable linear groups and simple walks. The relative equality requires finite entropy and centering plus finite second moment in Q; it needs no generation hypothesis. Strictness requires finite entropy and semigroup generation; it needs no centering or moment assumption. Corollary 29 now explicitly lists finite entropy, semigroup generation and the centered finite-second-moment projection to Q, without requiring a second moment on H.

The earlier centered five-step example remains valid. It addresses the independent failure of replacing semigroup generation by group generation, and its map U ↠ Z³ is already onto. It is not presented as an example for the newly corrected defect.

## Literature and bibliography

The generic `gp` citation has been removed. The remaining `jk` sentence states its actual relation among wreath-product sections, torsion-free rank and return probabilities. `Evidence/CITATION_REVIEW.md` identifies the primary text of the Erschler–Frisch cubic conjecture in §1.1 and the semigroup distinction in Remark 4.3; its version and alternate PDF title are retained. The companion spacing citation now points to the published certXiv:2612.00064 version 2, and the Stability citation points to its public repository with its written-versus-finite-formal scope. The unrelated resolver suggestions for those companions are not adopted. `references.bib` contains exactly the manuscript bibliography keys.

These corrections improve source traceability. They do not establish exhaustive priority for every classification claim, certify the full Jacoboni thesis comparison, or turn unavailable theorem-specific source records into verified statements. The precise outstanding comparison limits remain recorded in the audit.

## Formal and computational evidence

All finite Lean proof sources, the 79-declaration Target audit, dependency pins and exact finite programs are byte-identical to the published version. Fully qualified names now replace ambiguous short names in `CLAIMS.md`; the complete qualified report list is also copied to `Evidence/axiom-declarations.txt`. The inherited source build, axiom report and fresh Target replay concern these finite ingredients. The new surjectivity hypothesis and infinite counterexample are written proofs, with no claim that the complete entropy theorem was formalized.

The audit's earlier assertion that it found no counterexample has been corrected explicitly. Author-directed review instructions and suggested verdict wording have been removed from the audit and claim map. This document states the changes and their evidence; it does not prescribe an evaluation.
