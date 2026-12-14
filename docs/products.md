# Recovery without a logarithmic loss

These are new proofs of the two positive-discriminant estimates and an extension to reflection. Throughout, one compares with **all** other rows in $(X,2X]$. The cap is imposed only on the row being tested. See [the statements](../Challenge.lean) under `quadratic_bound`, `quartic_collisions` and `affine_collisions`.

## Packing integer determinants

Write $P(i)=S(i)T(i)>0$ with arbitrary integer factors. Suppose $U(i)^2=kP(i)+e$, where $U$ is injective, $e>0$, $R\le U(i)\le AR$ and $P(j)\le BP(i)$ throughout the population. An ordered collision has $i\ne j$, $T(i)=T(j)$ and $S(i)\le Y$. Put $s=S(i),t=S(j)$. Then $1\le t\le BY$ and $s\ne t$ by injectivity.

Fix $s,t$. To simplify notation interchange both coordinates of every solution if needed so that $s>t$. Two solutions have roots $(x,y),(z,w)$. Elimination gives

$$
s y^2+t e=t x^2+s e,\qquad
s(xw-zy)(xw+zy)=e(s-t)(x-z)(x+z).
$$
If the first roots differ, the determinant is a nonzero integer. Since $xw+zy\ge R(x+z)$, we get $R<e|x-z|$. The bin $\lfloor e x/R\rfloor$ therefore separates the solutions. Equal first roots force equal second roots by positivity. With the original ordered pair $s,t$, store the bin of the root belonging to the larger removed factor. The resulting code is injective and gives

$$
\#\{\text{ordered collisions}\}\le B(eA+1)Y^2.
$$
This uses no estimate for Pell equations, no divisibility of either removed factor by the other, and no upper bound on $Y$. See [Square](../RoughParity/Square.lean), [Packing](../RoughParity/Packing.lean) and [Collisions](../RoughParity/Collisions.lean).

| Product | Root $U$ | $(R,A,B,e)$ | Upper bound |
|---|---|---|---|
| $n(n+1)(3n+1)(3n+2)$ | $9n(n+1)+1$ | $(9X^2,7,16,1)$ | $128Y^2$ |
| $(an+b)(cn+d)$ | $2acn+ad+bc$ | $(acX,5,25,(ad-bc)^2)$ | $25(5(ad-bc)^2+1)Y^2$ |

The quartic estimate holds for integer $X\ge1$. The second requires positive integer $a,c$, integer $b,d$, $ad\ne bc$ and $X\ge\max(1,2|b|,2|d|)$. Natural-number truncation in the affine evaluation is then inactive.

## Uniform tail estimate

For a finite set of primes $P$ let $S_P$ keep complete valuations there. Set $M(P,N)=\sum_{1\le n\le N} S_P(n)^\gamma$. For a new prime $p$, separating multiples of $p$ gives the exact recursion

$$
 M(P\cup\{p\},N)-M(P,N)
 =p^\gamma M(P\cup\{p\},\lfloor N/p\rfloor)-M(P,\lfloor N/p\rfloor).
$$
Iterating the difference and bounding the old moment gives $\displaystyle M(P,N)\le N\prod_{p\in P}(1+(p^\gamma-1)/(p-p^\gamma))$. With $P$ the primes up to $y\ge1$, $0\le\gamma\le1/2$ and $\gamma\log y\le v$, the product is at most $\exp(8e^v v)$. The proof uses the factorial bound on $\sum_{p\le y}\log(p)/p$. See [Moment](../RoughParity/Moment.lean), [Euler](../RoughParity/Euler.lean), [Majorant](../RoughParity/Majorant.lean).

For $y=\exp(\log X/(C\log\log X))$ take $\gamma=16H\log\log X/\log X$, $v=16H/C$. Each injective site bounded above by $KX$ costs at most $K\exp(8e^v v)X/(\log X)^H$ rows where its small part exceeds $X^{1/16}$. Else the total small part is at most $X^{1/4}$, making the collision term $O(\sqrt X)$. The observer receives the **product** of rough cofactors with no labels. See [Projection](../RoughParity/Projection.lean), [TwoForms](../RoughParity/TwoForms.lean) and [Quartic](../RoughParity/Quartic.lean). A predictor can use the sign of the unique row where it is known, abstaining elsewhere. [FullSign](../RoughParity/FullSign.lean) proves the uniform estimate for arbitrary row signs.

## Reflected sites

The [reflected theorem](../RoughParity/ReflectedResult.lean) works uniformly for $3X\le N\le4X$. The two rows $n$ and $N-n$ have the same product. Consequently only the unordered pair can be identified. The exceptional rows must have a competitor $m\notin\{n,N-n\}$.

Here $U=|2n-N|$ satisfies $U^2=N^2-4n(N-n)$. The previous packing estimate is ineffective since $U$ can vanish and the additive term depends on $N$. For removed factors $s>t$ let $st=c^2D$ with $D$ squarefree. With $x,y$ the radii the equation becomes

$$
(tx)^2-D(cy)^2=-t(s-t)N^2=-K.
$$
[The divisor grouping argument](../RoughParity/Determinants.lean) adapted from the moment project costs a factor $\tau(K)$ and gives $K\mid2tc(xw-zy)$ within each group. Thus $(s-t)N^2\mid2c(xw-zy)$. For $x<z$, use $y\ge x$, $w\ge z$, the nonzero determinant and $c\le s$. The same elimination as above yields $3x\le2z$, separating the levels $\lfloor\log_2(2x^2)\rfloor$ with level zero assigned to zero. Two orientation bits recover the rows. This works even for a square discriminant. See [Spacing](../RoughParity/Spacing.lean) and [ReflectedNorm](../RoughParity/ReflectedNorm.lean).

For $X\ge24$ and $Y\le X$ the bound for ordered competitors after excluding reflection is

$$
24Y^2(1+\lfloor\log_2(2(4X)^2)\rfloor)\max_{1\le k\le X^6}\tau(k).
$$
The [uniform result](../RoughParity/UniformMirror.lean) absorbs the extra factors into $X^\epsilon$ for any fixed $\epsilon>0$. This use of the divisor estimate is recorded in [the port log](p1-port.json). The earlier positive-discriminant bound does not use a divisor estimate.
