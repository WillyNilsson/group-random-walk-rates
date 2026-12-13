# Targeted primary-source follow-up

13 December 2026. This note supplements the revision 1.4 source record after the mathematical source and PDF were frozen. It changes no mathematical claim, Lean input or PDF.

## Retrieved source identities

The primary PDFs were retrieved directly on 13 December 2026 and checked using their extracted full text. Their file identities and printed/PDF page mappings are recorded in `primary-pdf-identities.json`.

| Source | Bytes | SHA-256 |
|---|---:|---|
| Jacoboni, 2019 | 3,232,059 | `67d39fccf568175b49c1b6ee7cbe1e35bb037f9ab367a7ac8a4b6660ba31fc43` |
| Erschler–Zheng, 2020 | 3,317,478 | `881deeb95c963f264baa42011d70346f30d3827b5c7e43fe6bd704a5ce902f7a` |

## Jacoboni comparison

The primary [published PDF](https://www.numdam.org/item/10.5802/aif.3291.pdf) was recovered through Numdam. The locators are Theorem 1.2, p. 2124 (PDF page 5); Proposition 1.3, p. 2125 (PDF page 6); Theorem 1.9, p. 2126 (PDF page 7); and Proposition 2.30, p. 2135 (PDF page 16). Theorem 1.2 gives the lower return estimate for a torsion derived subgroup, and Proposition 1.3 gives the matching order for a split extension. Theorem 1.9(1) gives the torsion-free upper estimate with power (k−1)/(k+1) and logarithmic exponent 2/(k+1). Theorem 1.9(2) includes the additional nice-section condition, with its torsion not dividing k. Proposition 2.30 supplies the module/group Krull-dimension convention used in Rates. These printed statements support the specific comparisons made in the manuscript. This check does not include the entire doctoral thesis or an exhaustive priority comparison.

## Erschler–Zheng example

The primary [published PDF](https://www.numdam.org/item/10.5802/aif.3360.pdf), Theorem 1.5 on p. 1367 (PDF page 6), assumes a nondecreasing integer-valued τ with 0≤τ(n)≤nᶜ. It constructs a nilpotent-by-cyclic group and bounds its Følner function between exp((n+τ(n/C))/C) and Cn exp(n+τ(n)). For τ(n)=floor(n^(3/2)) and c=2, the hypotheses hold. Taking logarithms of both bounds gives order n^(3/2); the polynomial prefactor contributes only log n. The Rates exclusion example uses the comparison in the stated direction.

The published reference is Annales de l'Institut Fourier 70(4) (2020), 1363–1402, DOI 10.5802/aif.3360. The earlier packet retains a versioned arXiv citation; the printed theorem number used here is the same. Corollary 1.2 on p. 1364 (PDF page 3) also explicitly gives the direct-sum Følner lower-bound method cited in the manuscript.

These full-text checks resolve two source-access limitations recorded before the final packet freeze. They do not prove the new Rates results or establish exclusive priority.
