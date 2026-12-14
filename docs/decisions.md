# A common error for the model decisions

This note concerns the block coefficients of Theorem 3.2. The transition from the integer populations to those coefficients requires additional estimates in §§2–3.

Write $b_M=2H_{2M}-H_M$ and $r_M=b_M-\log M-\gamma-2\log2$. The increments of $b_M$ are $2/(2M+1)$. For $x>0$, the series for $\log((1+u)/(1-u))$ at $u=1/(2x+1)$ gives

$$
0\le \log(x+1)-\log x-\frac{2}{2x+1}
\le \frac1{8x^2}-\frac1{8(x+1)^2}.
$$

The harmonic number limit then gives $0\le r_M\le 1/(8M^2)$, with $r_M$ decreasing for $M\ge1$. See [Midpoint](../RoughParity/Midpoint.lean) and [Bias](../RoughParity/Bias.lean).

Given $|d_j|\le1$ for $j\ge1$ with $\sum_{j\ge1}d_j\log(1+1/j)$ summable, set

$$
A_M=b_M+\sum_{j\ge1}d_j(b_{(j+1)M}-b_{jM}),\qquad
c_d=\sum_{j\ge1}d_j\log(1+1/j).
$$

Subtracting the asymptotic expression leaves $r_M-\sum d_j(r_{jM}-r_{(j+1)M})$. The increments of the remainder telescope and are nonnegative. Thus **every** such coefficient lies above its asymptotic value by at most $1/(4M^2)$. Lean indexes the series by $k=j-1$. See [Corrections](../RoughParity/Corrections.lean).

| Decision | Model expression or increments | Correction |
|---|---|---|
| Integer certified | $2b_M-b_{2M}$ | $-\log2$ |
| Sign certified | $d_j=-(j-1)2^{-j}$ | $c_{\rm mono}$ |
| Integer guessed | $b_M$ | $0$ |
| Sign correlation | $d_{2j}=\binom{2j}{j}4^{-j}$, $d_{2j-1}=0$ | $c_{\rm sign}$ |

For the last line set $p_j=\binom{2j}{j}4^{-j}$. The bound $p_j\log(1+1/(2j))\le p_j/(2j)\le p_{j-1}-p_j$ proves convergence directly. The four correction constants are strictly ordered as listed. The [model result](../RoughParity/Decisions.lean) includes the exact values $4/3$ and $2$ for the two integer decisions at modulus one. The two other closed forms and the asymptotic transfer under the uniform and von Mangoldt laws still need proofs in Lean.

## A separate lower bound for the neighbouring observations

Take $y\ge16$, integer $k$ with $32\log(2X)\le k\log y$. [Smooth density](../RoughParity/Density.lean) gives $X\le k!\,\#\{X<n\le2X:P^+(n)\le y\}$. A prime mark in the band $y^{1/32}<p\le2\lfloor y/4\rfloor$ has total weight $\sum\log p/p\ge\log y/16$. Passing to the shorter dyad of length $\lfloor X/p\rfloor$ iterates this estimate. Summing charges over all marked primes of a smooth integer costs at most its logarithm. All floors and end effects are included in the formal proof.

On shifting the integers by one, at most a single witness is lost. If the first small part is greater than $X$, it must equal $n+1$, since a proper divisor of $n+1$ is at most $X$. A test can then recover any prescribed sign of $n$. For $X\ge2k!$ this gives normalized correlation at least $1/(2k!)$. Given a subsequence with $\log y/\log X$ bounded below by a positive constant one may keep $k$ fixed. [Necessary](../RoughParity/Necessary.lean) gives the implication for an entire array of signs, including oscillating cutoffs. No independence of the sites enters the proof.
