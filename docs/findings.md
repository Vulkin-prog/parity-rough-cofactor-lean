# Mathematical audit

Brice Pouly, [Parity information in a rough cofactor and exact reconstruction thresholds](https://doi.org/10.5281/zenodo.24578849). The [concordance](concordance.md) fixes the PDF and TeX locations. This is a proof development and an author-review log. No amendment of the source edition or priority claim is implied.

## Scope by printed result

| Source | Verified content and outstanding work |
|---|---|
| Theorem 1.1 | [Optimal bounded test](../RoughParity/Duality.lean) for arbitrary finite labels and signed masses. [Reconstruction](../RoughParity/Decoder.lean) when the least common multiple of the rough reading and modulus is at least $X$, allowing common factors and equality. The moment tail is proved. The five uniform estimates and the endpoint law need signed comparison and the Dickman limit. |
| Corollary 1.2 | Integer model values $4/3$ and $2$ are exact. The two sign closed forms and the transfer to the uniform and weighted laws remain open here. |
| Lemma 2.1 | The factorial and exponential-moment steps do not yet control the total error of the local model. Need a uniform signed sieve over entire lists. |
| Lemma 2.2 | Missing the band dispersion estimate with dependent shifts. The new product sieve concerns a different population. |
| Theorem 3.1 | The arbitrary-score limits under all three weights remain open, including the prime-weight endpoint correction. |
| Lemma 3.1 | Missing the signed comparison with a prescribed least member. A bound for a fixed list alone would not justify summation. |
| Theorem 3.2 | [Decision coefficients](decisions.md) with a common one-sided error at most $1/(4M^2)$ and strict order of the constants. The arithmetic limits require Theorem 3.1 and control of the harmonic approximation. |
| Proposition 4.1 | The negative-prime estimate and the endpoint family at density $1/2$ remain to be formalized. |
| Proposition 5.1 | Missing simultaneous sieve estimates after revealing three residues. The exact decoder does not supply these estimates. |
| Theorem 6.1 | Both assertions proved for every fixed $C,H>0$, with integer intercepts of either sign. The unlabelled observation is literally the product of the individual rough parts. See [the argument](products.md). |
| Lemma 6.1 | Stronger estimate $O_P(Y^2)$ for the number of ordered pairs, valid for every nonnegative integer cap. No logarithmic loss or smoothness condition on the factorization. |
| Theorem 7.1 | The necessary condition is proved, including arbitrary signs and oscillating cutoffs. The proof uses a dyadic smooth-count lower bound with explicit constant. Sufficiency needs cancellation on all exact-valuation cells. |
| Lemma 7.1 | No divisor-weighted Bombieri–Vinogradov estimate for Liouville is assumed or proved. This input and its use in sufficiency remain open here. |
| Theorem 7.2 | Exact reconstruction, recognition, pair ambiguity, elementary smooth and prime supplies, finite product sieve, parameter margins and extraction proved. The [count of marked configurations and its asymptotic assembly](incomplete-readings.pdf) are still handwritten. |
| Section 8 | [Transfer](../RoughParity/Sampling.lean) holds for every finite measure given integrability and the predictor itself. The prime mark law and quartic sign decomposition are proved. [Prediction](../RoughParity/FullSign.lean) from the unlabelled quartic product holds for any row signs at every logarithmic rate. Repeated draws can be included in the ambient space. The construction of a full sampling kernel is separate. |

## Changes proposed for a revision

* Replace the positive-discriminant calculation in Lemma 6.1 by determinant spacing. This removes all logarithms, including when a competing row has a large removed factor. The proof [extends to reflection](products.md) with subpower loss after identifying the two orientations. For a moving reflection centre an ordered decoder without this identification would fail.
* Separate the model error from the arithmetic transfer error in Theorem 3.2. The former has a sign and a uniform second-order bound. No rate for the latter follows from this calculation alone.
* Use the least common multiple criterion with the inclusive endpoint. In Theorem 7.2 the dyad has exactly $X$ integers, so a period equal to $X$ suffices. Incompleteness follows from the product caps. The two extra primes used solely to force incompleteness can be dropped in the alternative proof.
* For three incomplete readings the parameter inequalities allow $0<\theta<1/14$, $0<\kappa<(1/\theta-14)/6$. At $\theta=1/120$ the proposed upper endpoint increases from $59/5$ to $53/3$. This extension is subject to review of the remaining handwritten steps. It does not imply that a pair is uninformative about parity.

## Further verification

[Both original programs](replay.json) reproduced their archived JSON byte for byte with mpmath 1.3.0. [Independent tests](audit.json) include non-smooth removal rules, signed affine intercepts, the 4034 example, the joint multiplicity criterion inside the selected subset, reduced hyperbolas including modulus one and rational parameter endpoints. The cutoff in the finite example is fixed. It illustrates the combinatorics and gives no numerical lower bound in the asymptotic theorem.

No error in the printed conclusions follows from these checks. The [port](p1-port.json) provides the divisor estimate. The [other adaptations](reuse.json) include the norm argument and a shortened factorial estimate. All subsequent changes to the arguments and statements in this repository are the responsibility of this development.
