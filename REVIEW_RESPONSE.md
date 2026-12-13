# Response to the public review of certXiv:2612.00068 v2

13 December 2026. Manuscript revision 1.5. Willy Nilsson directed the work; ChatGPT/Codex prepared this correction. This response addresses public review `rev-30a375c1d114`; no private coaching material is included.

## Essential finite-generation qualifier

The abstract omitted an essential hypothesis. It now says that the countable extension's quotient maps onto a **finitely generated abelian** acting group. Theorem 28's body already required this condition, so its written statement is preserved. The change is substantive scope calibration, not a claim that the theorem holds for arbitrary countable acting quotients.

The review's locally finite quotient example lies outside the body theorem. It nevertheless correctly shows why the old abstract could be read too broadly: a proper-length second-moment convention on a countable union of finite groups permits a transient base walk, while all the characteristic-two prime multiplier images in its lamp module can be trivial. The revised abstract makes no such extension. The countable extension V itself remains allowed; finite generation is imposed on the specified acting quotient Q.

## Relative conditional entropy, rather than only absolute positivity

The proof now applies the quantitative estimate inside the proof of the dissociated-switch lemma (labeled `bits` in the source). It defines a block experiment for the lazy law and the revealed record D_n: every block label, cube choice and residual outcome is revealed, while every fair identity-versus-b switch bit stays hidden. The labels and nonswitch outcomes are sampled independently of those bits. Because b is in the extension kernel, D_n determines the entire U endpoint Y_an. Conditional on the record, the endpoint is a fixed translate of the independent switch sum.

The displayed inequality is now

\[
 H(X_{an}\mid Y_{an})\ge H(X_{an}\mid\mathcal D_n)
   =\mathbb E F(A_n)\ge n(\epsilon-C_\eta\epsilon^2)\log 2.
\]

The first comparison has the conditioning direction stated explicitly. The last estimate is averaged over the records. For each pair-loss bound, the proof uses the coarser conditioning from Lemma `bits` and averages the intervening cube choices; it does not invoke concentration after fixing those choices. Neither the reveal nor the selection rule uses a hidden switch bit. Choosing ε sufficiently small, dividing by an and undoing lazification gives the relative gap even if h_U is positive. No additional moment or centering hypothesis enters the strict direction.

A second AI agent gave a bounded structural check of this conditioning route. That check was not a new full classification review or a kernel proof.

## Source and verification identity

The old `c8801028904101a992f37831d1b07d9529811a7e` note identifies the **initial v1 finite-proof base**, which included manuscript 1.3. The onto-action repair was published in manuscript 1.4 / certXiv v2 at `4678e5bfd09994732357a0bfcc5a8cda7cb3b6a9`. The immediate baseline for manuscript 1.5 is that latter commit, not c880. The new source is bound by the package manifest; its supported submission source-commit field and new version-specific job must identify the actual newly published commit. No future commit hash is embedded into its own manuscript.

The observed public v2 receipt is included separately. Its Python job `job-c6194cccb299` earned TCB-2 at 4678e5bf. The earlier Lean job `job-cc9c52e43d7f` at c880 checked finite ingredients. All thirteen proof/build inputs and all four finite programs are unchanged, as are the wrapper and venue configuration. The 79 named axiom reports, 15 structured venue claims and four programs remain distinct records. `Proof/Target.lean` and `CLAIMS.md` give qualified names and hypotheses; no shortened name list is substituted for their full types.

The full growth classification, field estimates, matrix instantiations and entropy-limit arguments remain written. No new Lean or finite-program run is claimed for this prose revision. The PDF rebuild, changed-page inspection, byte comparisons, bibliography/manifest checks and exact upload round-trip receive their own revision-specific record.

## Finite illustration and historical law classes

The manuscript and claim map now say exactly what the 216-choice illustration checks. Its worst fibres are 42, 18 and 14, each exceeding 216^(3/8); the resulting numerical lower bound on log |F| is negative. The illustration checks finite row inequalities and multiplicity accounting, rather than exhibiting positive asymptotic growth. This does not change the finite theorem or the written arbitrary-scale construction.

The comparison paragraph now specifies the finite-support generating-law class in Alexopoulos and the finite symmetric generating-set walks in Pittet–Saloff-Coste. These restrictions were checked directly in the publisher/author primary sources, recorded in `Evidence/PRIMARY_SOURCE_FOLLOWUP_1.5.md`. The review's other citation-access limitations are retained honestly; no mismatched registry record is adopted and no exhaustive priority claim is made.

---

# Historical response: manuscript 1.4 to public v1 review

The following response is preserved as the earlier revision record. References to its then-current draft concern manuscript 1.4.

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
