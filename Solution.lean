module

public import RoughParity

/-! # Proofs of the advertised statements -/

open Finset Real Filter MeasureTheory
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace RoughParity
@[expose] public section
variable {α β : Type} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

/-- Prime decomposition of a logarithm, with multiplicities. -/
theorem Results.log_identity {n : ℕ} (hn : 0 < n) :
    log n = ∑ p ∈ n.primeFactors, (n.factorization p:ℝ)*log p :=
  RoughParity.log_identity hn

/-- The two parts recover the input, including zero. -/
theorem Results.parts  (P : Finset ℕ) (n : ℕ) : small P n*rough P n=n :=
  RoughParity.parts P n

/-- Multiplicativity of the retained prime powers. -/
theorem Results.small_mul {n m : ℕ} (P : Finset ℕ) (hn : 0<n) (hm : 0<m) :
    small P (n*m) = small P n*small P m :=
  RoughParity.small_mul P hn hm

/-- The unlabelled product can be computed after multiplying the forms. -/
theorem Results.rough_mul {n m : ℕ} (P : Finset ℕ) (hn : 0<n) (hm : 0<m) :
    rough P (n*m) = rough P n*rough P m :=
  RoughParity.rough_mul P hn hm

/-- Adding one prime leaves only multiples of this prime in the difference.
The two shorter sums have exactly the same endpoint. -/
theorem Results.moment_rec {P : Finset ℕ} {p : ℕ} (hp : p.Prime) (ha : p∉P) (γ : ℝ) (N : ℕ) :
    moment (insert p P) γ N - moment P γ N =
    tilt γ p*moment (insert p P) γ (N/p) - moment P γ (N/p) :=
  RoughParity.moment_rec hp ha γ N

/-- A nonasymptotic comparison with the exact geometric-prime model.
Only positivity of the one-prime increment is used. -/
theorem Results.moment_step {P : Finset ℕ} {p : ℕ} {γ K : ℝ} (hp : p.Prime) (ha : p∉P) (hγ : 0≤γ) (hh : γ≤1/2)
    (hk : 0≤K) (h : ∀ N,moment P γ N ≤ K*N) (N : ℕ) :
    moment (insert p P) γ N ≤ (1+excess γ p)*K*N :=
  RoughParity.moment_step hp ha hγ hh hk h N

/-- Exact finite Euler product majorant. -/
theorem Results.euler_moment {P : Finset ℕ} {γ : ℝ} (hp : ∀ p ∈ P,Nat.Prime p) (hγ : 0≤γ) (hh : γ≤1/2) (N : ℕ) :
    moment P γ N ≤ (∏ p ∈ P,(1+excess γ p))*N :=
  RoughParity.euler_moment hp hγ hh N

/-- An elementary uniform upper bound on the Euler product. -/
theorem Results.euler_bound {γ v y : ℝ} (hy : 1≤y) (hγ : 0≤γ) (hh : γ≤1/2) (hv : γ*log y≤v) :
    (∏ p ∈ ⌊y⌋₊.primesLE,(1+excess γ p)) ≤ exp (8*exp v*v) :=
  RoughParity.euler_bound hy hγ hh hv

/-- First estimate in §2.1 at finite length, uniform for every admissible tilt. -/
theorem Results.uniform_moment {γ v y : ℝ} (hy : 1≤y) (hγ : 0≤γ) (hh : γ≤1/2) (hv : γ*log y≤v) (N : ℕ) :
    moment ⌊y⌋₊.primesLE γ N ≤ exp (8*exp v*v)*N :=
  RoughParity.uniform_moment hy hγ hh hv N

/-- Markov's inequality for the complete dyad, without any distribution or
independence hypothesis on the values of the other forms. -/
theorem Results.tail_bound {C H : ℝ} {X K : ℕ} {f : ℕ → ℕ} (ha : admissible C H X) (hf : form X K f) :
    budget X H (factorCost C H*K) (tail C X f) :=
  RoughParity.tail_bound ha hf

/-- The signed measure duality in §§1,5 and 7, simultaneously for all
tests on a fixed observation and with a sign-valued maximizer. -/
theorem Results.duality  (F : Finset α) (z : α → ℝ) (o : α → β) :
    IsGreatest {r : ℝ | ∃ g : β → ℝ,(∀ b,|g b|≤1) ∧ r=|score F z o g|} (best F z o) :=
  RoughParity.duality F z o

/-- Both the equality endpoint and a noncoprime modulus are allowed. -/
theorem Results.observation_unique {X n m M : ℕ} {P : Finset ℕ} (hn : n∈rows X) (hm : m∈rows X)
    (hl : X≤(rough P n).lcm M) (he : observation P M n=observation P M m) : n=m :=
  RoughParity.observation_unique hn hm hl he

/-- Elementary midpoint remainder for the logarithm. -/
theorem Results.midpoint {x : ℝ} (hx : 0<x) :
    0≤log (x+1)-log x-2/(2*x+1) ∧
    log (x+1)-log x-2/(2*x+1) ≤ 1/(8*x^2)-1/(8*(x+1)^2) :=
  RoughParity.midpoint hx

/-- Effective second-order control of 2 H_(2M) - H_M after removing
its leading logarithm and constant. -/
theorem Results.bias_bounds {m : ℕ} (hm : 0<m) : 0≤bias m ∧ bias m≤1/(8*(m:ℝ)^2) :=
  RoughParity.bias_bounds hm

/-- Common sign and rate of the error in the block expansion. The
estimate is uniform over every summable score increment sequence
bounded by one, including increments of either sign. -/
theorem Results.correction_rate {M : ℕ} {d : ℕ → ℝ} (hm : 0<M) (hd : ∀ k,|d k|≤1)
    (hs : Summable (fun k => d k*logBlock k)) :
    Summable (fun k => d k*block M k) ∧
    0 ≤ coefficient M d-(log M+coeff+correction d) ∧
    coefficient M d-(log M+coeff+correction d) ≤ 1/(4*(M:ℝ)^2) :=
  RoughParity.correction_rate hm hd hs

/-- The increments for the sign decision have finite logarithmic cost. -/
theorem Results.sign_sum  : Summable fun k => signGain k*logBlock k :=
  RoughParity.sign_sum

/-- The monochromatic decision increments are summable with the block weights. -/
theorem Results.mono_sum  : Summable fun k => monoGain k*logBlock k :=
  RoughParity.mono_sum

/-- Strict ordering of the corrections. In particular the sign certificate
constant is at least minus one half. -/
theorem Results.ordered_constants  :
    -log 2<correction monoGain ∧ correction monoGain<0 ∧ 0<correction signGain :=
  RoughParity.ordered_constants

/-- The four block coefficients of Theorem 3.2 differ from their
asymptotes by at most 1/(4 M²), all in the same direction. This is an
estimate for the model independently of its transfer to integer cells. -/
theorem Results.decision_coefficients  {M : ℕ} (hm : 0<M) :
    accurate M (2*mid M-mid (2*M)) (-log 2) ∧
    accurate M (coefficient M monoGain) (correction monoGain) ∧
    accurate M (mid M) 0 ∧
    accurate M (coefficient M signGain) (correction signGain) :=
  RoughParity.decision_coefficients hm

/-- The two integer coefficients displayed for the cofactor alone. -/
theorem Results.integer_constants  : mid 1=2 ∧ 2*mid 1-mid 2=4/3 :=
  RoughParity.integer_constants

/-- Difference of two square relations for the same ordered ratio.
The fixed additive shift appears exactly once. -/
theorem Results.determinant {x y z w s t e : ℤ} (h₁ : s*y^2+t*e=t*x^2+s*e) (h₂ : s*w^2+t*e=t*z^2+s*e) :
    s*(x*w-z*y)*(x*w+z*y)=e*(s-t)*(x-z)*(x+z) :=
  RoughParity.determinant h₁ h₂

/-- Separation by an absolute fraction of the root scale. No squarefree
decomposition or unit group is needed, even for a square ratio. -/
theorem Results.separated {x y z w s t e R : ℤ} (hr : 0<R) (he : 0<e)
    (ht : 0<t) (hn : t<s) (hx : R≤x) (hy : R≤y) (hz : R≤z) (hw : R≤w)
    (h₁ : s*y^2+t*e=t*x^2+s*e) (h₂ : s*w^2+t*e=t*z^2+s*e) (h : x≠z) :
    R < e*|x-z| :=
  RoughParity.separated hr he ht hn hx hy hz hw h₁ h₂ h

/-- Lemma 6.1 with all logarithmic losses removed. This counts every
ordered pair, works for any exact factorization, and allows every Y. -/
theorem Results.quadratic_bound {F : Finset ℕ} {P U S T : ℕ → ℕ} {k e R A B : ℕ} (hd : squareData F P U k e R A B) (hf : ∀ i ∈ F,P i=S i*T i)
    (Y : ℕ) :
    (collisions F S T Y).card ≤ B*(e*A+1)*Y^2 :=
  RoughParity.quadratic_bound hd hf Y

/-- Lemma 6.1 on all positive dyads, with explicit absolute constant 128
for the quartic. This also counts ordered pairs. -/
theorem Results.quartic_collisions {X : ℕ} (hx : 0<X) (P : Finset ℕ) (Y : ℕ) :
    (collisions (rows X) (fun n => small P (quartic n)) (fun n => rough P (quartic n)) Y).card
    ≤ 128*Y^2 :=
  RoughParity.quartic_collisions hx P Y

/-- Lemma 6.1 for arbitrary integer intercepts. The constant depends
only on the determinant, once the specified dyad conditions hold. -/
theorem Results.affine_collisions {X a c : ℕ} {b d : ℤ} (ha : 0<a) (hc : 0<c) (hne : (a:ℤ)*d-b*c≠0)
    (hx : 0<X) (hb : 2*b.natAbs≤X) (hd : 2*d.natAbs≤X) (P : Finset ℕ) (Y : ℕ) :
    (collisions (rows X) (fun n => small P (aff a b n*aff c d n))
      (fun n => rough P (aff a b n*aff c d n)) Y).card ≤ 25*(detSq a b c d*5+1)*Y^2 :=
  RoughParity.affine_collisions ha hc hne hx hb hd P Y

/-- Theorem 6.1, quartic case. Uniqueness against *all* rows in the dyad.
The constant is independent of X for each positive C and H. -/
theorem Results.quartic_reconstruction {C H : ℝ} (hc : 0<C) (hh : 0<H) :
    ∃ K : ℝ, ∀ᶠ X : ℕ in atTop,
      ((ambiguous X (four C X)).card:ℝ) ≤ K*X/(log X)^H :=
  RoughParity.quartic_reconstruction hc hh

/-- Theorem 6.1, arbitrary pair of affine forms. Neither the cofactor of
the second row nor the assignment of primes to sites is given. -/
theorem Results.affine_reconstruction {a c : ℕ} {b d : ℤ} {C H : ℝ} (ha : 0<a) (hc : 0<c) (hne : (a:ℤ)*d-b*c≠0)
    (hC : 0<C) (hh : 0<H) :
    ∃ K : ℝ, ∀ᶠ X : ℕ in atTop,
      ((ambiguous X (two a b c d C X)).card:ℝ) ≤ K*X/(log X)^H :=
  RoughParity.affine_reconstruction ha hc hne hC hh

/-- In a congruence class for the norm, consecutive smaller coordinates
grow by a factor at least 3/2. The zero coordinate is permitted. -/
theorem Results.integer_gap {s t x y z w c e : ℤ} (he : 0<e) (hc : 0<c) (hc' : c≤s) (hst : t<s)
    (hx : 0≤x) (hxy : x≤y) (hzw : z≤w) (hz : x<z)
    (h₁ : s*y^2+t*e=t*x^2+s*e) (h₂ : s*w^2+t*e=t*z^2+s*e)
    (hd : (s-t)*e ∣ 2*c*(x*w-z*y)) :
    3*x≤2*z :=
  RoughParity.integer_gap he hc hc' hst hx hxy hzw hz h₁ h₂ hd

/-- Each solution admits two choices of orientation in each coordinate.
The same argument covers a square discriminant and either vanishing root. -/
theorem Results.count_norm {s t N : ℕ} {S : Finset α} {x y : α → ℕ} {tag : α → Bool × Bool} (hst : t<s) (ht : 0<t) (hn : 0<N)
    (hs : ∀ a ∈ S,x a≤N ∧ y a≤N ∧ rel (N^2) s t (x a) (y a))
    (hi : ∀ a ∈ S,∀ b ∈ S, tag a=tag b → x a=x b → y a=y b → a=b) :
    S.card ≤ (normK N s t).divisors.card*((level N+1)*4) :=
  RoughParity.count_norm hst ht hn hs hi

/-- Finite estimate uniform in the centre N, the cap and the factorization.
There are no conditions on the prime factors of the removed part. -/
theorem Results.reflect_count {N X Y : ℕ} {S T : ℕ → ℕ} (hx : 24≤X) (h₁ : 3*X≤N) (h₂ : N≤4*X) (hy : Y≤X)
    (hf : ∀ n ∈ rows X,reflected N n=S n*T n) :
    (reflectPairs X N S T Y).card ≤ Y^2*loss X :=
  RoughParity.reflect_count hx h₁ h₂ hy hf

/-- Reflected collision estimate in §6.2, with the cap free and the
exceptional-set quantifiers explicit. The bound applies to ordered pairs. -/
theorem Results.uniform_reflected_count {ε : ℝ} (he : 0<ε) :
    ∀ᶠ X : ℕ in atTop,∀ N,3*X≤N → N≤4*X → ∀ Y ≤ X,
      ∀ S T : ℕ → ℕ,(∀ n ∈ rows X,reflected N n=S n*T n) →
      ((reflectPairs X N S T Y).card:ℝ) ≤ (Y:ℝ)^2 * (X:ℝ)^ε :=
  RoughParity.uniform_reflected_count he

/-- Reflected-product reconstruction in §6.2, with a common constant and
a common threshold for all N in the closed interval [3X,4X]. -/
theorem Results.mirror_reconstruction {C H : ℝ} (hc : 0<C) (hh : 0<H) :
    ∃ K : ℝ,∀ᶠ X : ℕ in atTop, ∀ N,3*X≤N → N≤4*X →
      ((unresolved X N (mirror C X N)).card:ℝ) ≤ K*X/(log X)^H :=
  RoughParity.mirror_reconstruction hc hh

/-- A supply of logarithmic weight on an inner band of the cutoff. -/
theorem Results.band_weight {y : ℝ} (hy : 16≤y) : log y/16 ≤ ∑ p ∈ band y,weight p :=
  RoughParity.band_weight hy

/-- Explicit positive proportion of smooth numbers on each dyad, using
only factorial estimates. No smooth-number asymptotic is assumed. -/
theorem Results.smooth_density {y : ℝ} (hy : 16≤y) (k X : ℕ)
    (hb : 32*log (2*X)≤(k:ℝ)*log y) :
    X≤(smooth X y).card*k.factorial :=
  RoughParity.smooth_density hy k X hb

/-- The first reading can reveal the full neighbour. -/
theorem Results.full_neighbour {z : ℝ} {X n : ℕ} (hn : n∈rows X) (h : X<(readers z n).1) :
    (readers z n).1=n+1 :=
  RoughParity.full_neighbour hn h

/-- Entirely explicit lower bound from the first coordinate alone.
The single lost row accounts for shifting the endpoint. -/
theorem Results.prediction_lower {X : ℕ} {a : ℕ → ℝ} (ha : ∀ n,0<n → |a n|=1) (hx : 0<X) (z : ℝ) :
    ((smooth X z).card:ℝ) ≤ best (rows X) a (readers z)+1 :=
  RoughParity.prediction_lower ha hx z

/-- The revealed part is large enough to predict signs on a fixed power scale. -/
theorem Results.positive_reading {X k : ℕ} {y : ℝ} (hy : 16≤y) (hx : 2*k.factorial≤X)
    (hs : 32*log (2*X)≤(k:ℝ)*log y)
    {f : ℕ → ℝ} (hf : ∀ n,0<n → |f n|=1) :
    1/(2*(k.factorial:ℝ)) ≤ prediction f X y :=
  RoughParity.positive_reading hy hx hs hf

/-- Necessity remains true for any triangular array of signs and for
oscillating cutoffs with no upper bound. -/
theorem Results.necessary {z : ℕ → ℝ} {a : ℕ → ℕ → ℝ} (hz : ∀ᶠ X in atTop,1≤z X)
    (ha : ∀ X n,0<n → |a X n|=1)
    (hp : Tendsto (fun X => prediction (a X) X (z X)) atTop (𝓝 0)) :
    Tendsto (fun X => log (z X)/log X) atTop (𝓝 0) :=
  RoughParity.necessary hz ha hp

/-- The necessity direction of Theorem 7.1. -/
theorem Results.liouville_necessary {z : ℕ → ℝ} (hz : ∀ᶠ X in atTop,1≤z X)
    (hp : Tendsto (fun X => prediction Lsign X (z X)) atTop (𝓝 0)) :
    Tendsto (fun X => log (z X)/log X) atTop (𝓝 0) :=
  RoughParity.liouville_necessary hz hp

/-- Recovery in Theorem 7.2 against every row of the full dyad,
including the exact period X and non-coprime readings. -/
theorem Results.exact_triple {X n m : ℕ} {z : ℝ} (hn : n∈rows X) (hm : m∈rows X) (hl : X≤period (readers z n))
    (he : readers z n=readers z m) : n=m :=
  RoughParity.exact_triple hn hm hl he

/-- Membership is a function of the observation, even when tested
against the entire dyad. -/
theorem Results.recognizable  (X : ℕ) (z B : ℝ) :
    ∃ R : Finset (ℕ × ℕ × ℕ), ∀ n ∈ rows X, n∈accepted X z B ↔ readers z n∈R :=
  RoughParity.recognizable X z B

/-- For any subset satisfying the product caps and period criterion,
the three exceptional pair sets together have size at most
3 X^(1-(v-u)/2). The population need not be random or typical. -/
theorem Results.pair_ambiguity {u v : ℝ} (hu : 0<u) (hv : u<v) :
    ∀ᶠ X : ℕ in atTop, ∀ z : ℝ,∀ F ⊆ accepted X z ((X:ℝ)^(1-v)),
      ((badPairs F z ((X:ℝ)^u)).card:ℝ) ≤ 3*(X:ℝ)^(1-(v-u)/2) :=
  RoughParity.pair_ambiguity hu hv

/-- No circular separation across the endpoints is required. Split the
frequencies into two half intervals. -/
theorem Results.large_sieve {H : ℕ} {J : Finset ℝ} (hb : ∀ x ∈ J,0≤x ∧ x≤1) (hs : ∀ x ∈ J,∀ y ∈ J,x≠y → 1≤H*|x-y|)
    (N : ℕ) (a : ℕ → ℂ) :
    (∑ x ∈ J,‖∑ n ∈ range N,a n*character x n‖^2) ≤
      2*((N:ℝ)+H*(1+log H)) * ∑ n ∈ range N,‖a n‖^2 :=
  RoughParity.large_sieve hb hs N a

/-- Farey fractions of denominator at most D, without a primitivity
hypothesis on the original representation. Each frequency is counted once. -/
theorem Results.rational_sieve {D : ℕ} (J : Finset ℚ) (hb : ∀ x ∈ J,0≤x ∧ x≤1 ∧ x.den≤D)
    (N : ℕ) (a : ℕ → ℂ) :
    (∑ x ∈ J,energy N a x) ≤ 2*((N:ℝ)+D^2*(1+log ((D:ℝ)^2))) *
      ∑ n ∈ range N,‖a n‖^2 :=
  RoughParity.rational_sieve J hb N a

/-- Weighted large sieve, with the minimum allowed denominator tracked. -/
theorem Results.weighted_sieve {h Q : ℕ} {J : Finset ℚ} (hh : 0<h) (hb : ∀ x ∈ J,0≤x ∧ x≤1 ∧ h≤x.den ∧ x.den≤Q)
    (N : ℕ) (a : ℕ → ℂ) :
    ∑ x ∈ J,energy N a x / x.den ≤
      (Nat.log 2 Q+1:ℝ)*(scaleCost h Q N * ∑ n ∈ range N,‖a n‖^2) :=
  RoughParity.weighted_sieve hh hb N a

/-- Energy after collecting aliases of reduced fractions. -/
theorem Results.average_energy {h Q : ℕ} {M : Finset ℕ} (hh : 0<h) (hm : moduli M h Q) (N : ℕ) (a : ℕ → ℂ) :
    (∑ q ∈ M,(∑ x ∈ frequencies q,energy N a x)/q) ≤
      varianceCost h Q N * ∑ n ∈ range N,‖a n‖^2 :=
  RoughParity.average_energy hh hm N a

/-- The second moment of counts modulo q as a sum over frequencies. -/
theorem Results.parseval {A : Finset ℕ} {N q : ℕ} (ha : A⊆range N) (hq : 0<q) :
    ∑ r ∈ range q,energy N (flag A) ((r:ℚ)/q) =
      q * ∑ r ∈ range q,hist A q r^2 :=
  RoughParity.parseval ha hq

/-- Aggregate residue variance with the gain from the smallest prime.
For Q strictly below N by a fixed power and h a positive power, this is
o(N^2) with a power saving. -/
theorem Results.residue_variance {A M : Finset ℕ} {h Q N : ℕ} (hh : 0<h) (hm : moduli M h Q) (ha : A⊆range N) :
    (∑ q ∈ M,variance A q) ≤ varianceCost h Q N*A.card :=
  RoughParity.residue_variance hh hm ha

/-- A reduced modular hyperbola has exactly totient many points. -/
theorem Results.curve_size {q c : ℕ} (hq : 0<q) (hc : c.Coprime q) :
    (curve q c).card=q.totient :=
  RoughParity.curve_size hq hc

/-- Exact product counts by histograms on the modular hyperbola. -/
theorem Results.hits_formula {q : ℕ} (A B : Finset ℕ) (hq : 0<q) (c : ℕ) :
    (hits A B q c:ℝ)=∑ p ∈ curve q c,hist A q p.1 * hist B q p.2 :=
  RoughParity.hits_formula A B hq c

/-- No factorization or distribution assumption on the populations.
Each modulus has its own target, chosen even after observing the two sets. -/
theorem Results.product_sieve {h Q U V : ℕ} {A B M : Finset ℕ} (hh : 0<h) (hm : moduli M h Q) (ha : A ⊆ range U)
    (hb : B ⊆ range V) (c : ℕ → ℕ) (hc : ∀ q ∈ M,(c q).Coprime q) :
    (∑ q ∈ M, |(hits A B q (c q):ℝ)-expected A B q|) ≤
      spread h Q U A * spread h Q V B + spread h Q U A * mass Q B +
        mass Q A * spread h Q V B :=
  RoughParity.product_sieve hh hm ha hb c hc

/-- Adding a new prime to the modulus reduces the main term by at
least a factor p. -/
theorem Results.additional_prime  (A B : Finset ℕ) {q p : ℕ} (hq : 0<q)
    (hp : p.Prime) (hn : ¬p∣q) :
    expected A B (q*p) ≤ expected A B q / p :=
  RoughParity.additional_prime A B hq hp hn

/-- All prime-power corrections are paid for by a telescoping sum. -/
theorem Results.step_weight {n : ℕ} (hn : 0<n) :
    log (n+1:ℕ)/(n:ℝ) ≤ weight (n+1)+(potential n-potential (n+1)) :=
  RoughParity.step_weight hn

/-- Effective Mertens bounds with unit leading coefficient. -/
theorem Results.mertens_effective {x : ℝ} (hx : 1≤x) :
    log x - (3+log 2) ≤ ∑ p ∈ ⌊x⌋₊.primesLE,weight p ∧
    (∑ p ∈ ⌊x⌋₊.primesLE,weight p) ≤ log x+log 4 :=
  RoughParity.mertens_effective hx

/-- A sharp elementary lower bound on reciprocal prime mass in (x,y]. -/
theorem Results.reciprocal_band {x y : ℝ} (hx : 1≤x) (hxy : x≤y) :
    log y-log x-(3+log 2+log 4) ≤
      log y*∑ p ∈ ⌊y⌋₊.primesLE \ ⌊x⌋₊.primesLE,1/(p:ℝ) :=
  RoughParity.reciprocal_band hx hxy

/-- An effective lower bound for the reciprocal mass of a prime band. -/
theorem Results.power_supply {u v z : ℝ} (hu : 0<u) (hv : u<v) (hz : 1<z)
    (h : 2*(3+log 2+log 4) ≤ (v-u)*log z) :
    (v-u)/(2*v) ≤ ∑ p ∈ ⌊z^v⌋₊.primesLE \ ⌊z^u⌋₊.primesLE,1/(p:ℝ) :=
  RoughParity.power_supply hu hv hz h

/-- Tiny primes can be discarded *before* looking at any marked population. -/
theorem Results.small_average {y : ℝ} (hy : 1≤y) (N : ℕ) :
    (∑ n ∈ Icc 1 N,log (small ⌊y⌋₊.primesLE n)) ≤ 4*N*log y :=
  RoughParity.small_average hy N

/-- Both marginals are strictly longer than every modulus, including
one extra prime up to z. -/
theorem Results.margins {L κ t : ℝ} (hk : 0<κ) (ht : 0<t) (he : L=6*κ+14+100*t) :
    let b := sitePower κ t
    let P := primePower κ t
    let R := splitPower L κ t
    1<P-t/4 ∧ P+t/4<2*(b-t/4) ∧ 1+2*(b+t/4)<R-t/2 ∧
    b+t/4+(2+t)+(κ+t)<P-t/2 ∧ 2*(b+t/4)+(2+t)+(κ+t)<L ∧
    0<(κ+t)/L ∧ (κ+t)/L<1 :=
  RoughParity.margins hk ht he

/-- Any θ in (0,1/14) and any κ strictly between 0 and (1/θ-14)/6
allow this parameter choice. -/
theorem Results.choose_slack {κ θ : ℝ} (ht : 0<θ) (hk : 0<κ) (hh : κ<(1/θ-14)/6) :
    θ<1/14 ∧ ∃ t : ℝ,0<t ∧ 1/θ=6*κ+14+100*t :=
  RoughParity.choose_slack ht hk hh

/-- Numeric implications of the marked construction, with logarithms
expressed in units of log z. -/
theorem Results.mark_exponents {L κ t : ℝ} (hk : 0<κ) (ht : 0<t) (he : L=6*κ+14+100*t)
    {u a b f g : ℝ}
    (hu : L-primePower κ t-t/2≤u) (hu' : u≤L-primePower κ t+t/2)
    (ha : sitePower κ t-t/4≤a) (ha' : a≤sitePower κ t+t/4)
    (hb : sitePower κ t-t/4≤b) (hb' : b≤sitePower κ t+t/4)
    (hf : 0≤f) (hg : 0≤g) (hfg : f+g≤2+t) :
    L<u+a+b ∧ u+(a+f)≤L-(κ+t) ∧ u+(b+g)≤L-(κ+t) ∧
      a+f+(b+g)≤L-(κ+t) :=
  RoughParity.mark_exponents hk ht he hu hu' ha ha' hb hb' hf hg hfg

/-- Meeting the three product caps strictly below X already ensures
incompleteness. The two extra large prime marks can be omitted. -/
theorem Results.automatic_incomplete {z : ℝ} {X n : ℕ} {B : ℝ} (hn : n∈rows X) (hz : B<X)
    (ha : shortPair B (pair12 z n)) (hb : shortPair B (pair13 z n)) :
    incomplete z n :=
  RoughParity.automatic_incomplete hn hz ha hb

/-- Sufficient conditions on marked prime factors for a row to pass the three-reading test. -/
theorem Results.marked_accepted {L κ t z : ℝ} {X n a b f g : ℕ} (hz : 1<z) (hx : 0<X) (hL : exponent z X=L)
    (hk : 0<κ) (ht : 0<t) (he : L=6*κ+14+100*t)
    (hm : marked X z L κ t n a b f g) (hc : exponent z f + exponent z g ≤ 2+t) :
    n∈accepted X z (z^(L-(κ+t))) :=
  RoughParity.marked_accepted hz hx hL hk ht he hm hc

/-- Finite density transfer. No assumption of independence of the two
excess factors is used. Every acceptable row is tested on the full dyad. -/
theorem Results.extract_rows {L κ t z : ℝ} {X R : ℕ} {F : Finset α} {n a b f g : α → ℕ} (hz : 1<z) (hx : 0<X) (hL : exponent z X=L)
    (hk : 0<κ) (ht : 0<t) (he : L=6*κ+14+100*t)
    (hm : ∀ i ∈ F,marked X z L κ t (n i) (a i) (b i) (f i) (g i))
    (hmul : ∀ m,(F.filter fun i => n i=m).card≤R)
    (hav : ∑ i ∈ F,(exponent z (f i)+exponent z (g i)) ≤ (2+t/2)*F.card) :
    t/2*F.card ≤ (2+t)*((accepted X z (z^(L-(κ+t)))).card:ℝ)*R :=
  RoughParity.extract_rows hz hx hL hk ht he hm hmul hav

/-- Both transfer inequalities of §8, pointwise in the chosen predictor.
Any extra draws can be included in the probability space. -/
theorem Results.transfer  (U D d : Ω → ℝ) (hu : ∀ i, |U i|≤1) (hd : ∀ i, |D i|≤1)
    (ht : ∀ i, |d i|≤1) (hs : MeasurableSet {i | D i≠d i})
    (ha : Integrable (fun i => U i*D i) μ) (hb : Integrable (fun i => U i*d i) μ) :
    |∫ i,U i*D i ∂μ| ≤ |∫ i,U i*d i ∂μ|+2*μ.real {i | D i≠d i} :=
  RoughParity.transfer U D d hu hd ht hs ha hb

/-- The logarithmically weighted prime draw is a probability distribution. -/
theorem Results.draw_law  {n : ℕ} (hn : 1<n) :
    (∀ p,0≤draw n p) ∧ ∑ p ∈ n.primeFactors,draw n p=1 :=
  RoughParity.draw_law hn

/-- The quartic sign is the product of the two cofactor signs. -/
theorem Results.sign_product  (P : Finset ℕ) (n : ℕ) :
    Lsign (quartic n) = Lsign (small P (quartic n))*Lsign (rough P (quartic n)) :=
  RoughParity.sign_product P n

/-- The unlabelled quartic observation predicts any sequence of row signs
with an explicit rate, uniformly over those signs. -/
theorem Results.product_predicts {C H : ℝ} (hc : 0<C) (hh : 0<H) :
    ∃ K : ℝ,∀ᶠ X : ℕ in atTop,∀ a : ℕ → ℝ,(∀ n,0<n → |a n|=1) →
      1-best (rows X) a (four C X)/X ≤ K/(log X)^H :=
  RoughParity.product_predicts hc hh

end
end RoughParity
end
