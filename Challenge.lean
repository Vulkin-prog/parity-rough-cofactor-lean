module

public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Log.Sum
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Data.Nat.Prime.Factorial
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Rat.Squarefree
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Liouville
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.Tactic.LinearCombination

/-!
# Parity, cell decisions and reconstruction from products

The independent statement file uses Mathlib only.
-/

open Finset Real Filter MeasureTheory
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace RoughParity
@[expose] public section
variable {α β : Type} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

/-- The two positive roots satisfy this relation when their polynomial
values differ by the ratio of the removed factors. -/
def rel (e s t x y : ℕ) := s*y^2+t*e=t*x^2+s*e

/-- Store the bin of the root belonging to the larger removed factor. -/
def bucket (e R s t x y : ℕ) := if t<s then e*x/R else e*y/R

/-- Square identity and bounded variation of the two size scales.
P is the integer before removal and U the positive square root. -/
def squareData (F : Finset ℕ) (P U : ℕ → ℕ) (k e R A B : ℕ) :=
  0<e ∧ 0<R ∧ Set.InjOn U F ∧
  (∀ i ∈ F, 0<P i ∧ R≤U i ∧ U i≤A*R ∧ U i^2=k*P i+e) ∧
  ∀ i ∈ F, ∀ j ∈ F,P j≤B*P i

/-- All ordered collisions, with the cap on the first row only. -/
def collisions (F : Finset ℕ) (S T : ℕ → ℕ) (Y : ℕ) :=
  {p ∈ F ×ˢ F | S p.1≤Y ∧ p.1≠p.2 ∧ T p.1=T p.2}

/-- A triple of integers attached to an ordered collision. -/
def code (U S : ℕ → ℕ) (e R : ℕ) (p : ℕ × ℕ) :=
  (S p.1,S p.2,bucket e R (S p.1) (S p.2) (U p.1) (U p.2))

/-- Reciprocal prime weight with a logarithmic numerator. -/
def weight (p : ℕ) := log p / p

/-- Product of the complete prime powers at the selected places. -/
def small (P : Finset ℕ) (n : ℕ) := ∏ p ∈ P,p^n.factorization p

/-- The complementary cofactor. -/
def rough (P : Finset ℕ) (n : ℕ) := n / small P n

/-- Exponential tilt of the logarithm. -/
def tilt (γ : ℝ) (n : ℕ) := exp (γ*log n)

/-- Unnormalized moment on the first N positive integers. -/
def moment (P : Finset ℕ) (γ : ℝ) (N : ℕ) := ∑ n ∈ Icc 1 N,tilt γ (small P n)

/-- The excess over one of the local Euler factor. -/
def excess (γ : ℝ) (p : ℕ) := (tilt γ p-1)/(p-tilt γ p)

/-- Real prime boundary of the experiment. -/
def cutoff (C : ℝ) (X : ℕ) := exp (log X/(C*log (log X)))

/-- The primes whose full valuations are erased. -/
def erased (C : ℝ) (X : ℕ) := ⌊cutoff C X⌋₊.primesLE

/-- The exponent at which one affine factor above X^(1/16) pays the full loss. -/
def gammaX (H : ℝ) (X : ℕ) := 16*H*log (log X)/log X

/-- A single bound valid for every injective form. -/
def factorCost (C H : ℝ) := exp (8*exp (16*H/C)*(16*H/C))

/-- Simultaneous finite-scale conditions. -/
def admissible (C H : ℝ) (X : ℕ) :=
  0<C ∧ 0<H ∧ 1<log X ∧ gammaX H X ≤ 1/2

/-- The half-open dyad, endpoints as in the paper. -/
def rows (X : ℕ) := Ioc X (2*X)

/-- An affine function can be replaced with any injection of comparable size. -/
def form (X K : ℕ) (f : ℕ → ℕ) := Set.InjOn f (rows X) ∧
  ∀ i ∈ rows X, 0<f i ∧ f i ≤ K*X

/-- Exceptional rows of one form. -/
def tail (C : ℝ) (X : ℕ) (f : ℕ → ℕ) :=
  {n ∈ rows X | log X/16 < log (small (erased C X) (f n))}

/-- Finite cardinal estimate with the prescribed logarithmic power. -/
def budget (X : ℕ) (H A : ℝ) (F : Finset ℕ) :=
  F.card*(log X)^H ≤ A*X

/-- Rows for which some *different* row gives the same observation. -/
def ambiguous (X : ℕ) (T : ℕ → ℕ) :=
  {n ∈ rows X | ∃ m ∈ rows X,n≠m ∧ T n=T m}

/-- Integer cap for an observation made of at most four factors. -/
def cap (X : ℕ) := ⌊exp (log X/4)⌋₊

/-- Natural value after truncation at zero. The dyad hypotheses below
ensure that the truncation is never active on any observed row. -/
def aff (a : ℕ) (b : ℤ) (n : ℕ) := ((a:ℤ)*n+b).toNat

/-- Parameters do not have to be primitive or coprime. -/
def detSq (a : ℕ) (b : ℤ) (c : ℕ) (d : ℤ) := ((a:ℤ)*d-b*c).natAbs^2

/-- Root attached to the product of two increasing affine forms. -/
def root2 (a : ℕ) (b : ℤ) (c : ℕ) (d : ℤ) (n : ℕ) :=
  c*aff a b n+a*aff c d n

/-- The first product in Theorem 6.1. -/
def two (a : ℕ) (b : ℤ) (c : ℕ) (d : ℤ) (C : ℝ) (X n : ℕ) :=
  rough (erased C X) (aff a b n)*rough (erased C X) (aff c d n)

/-- Complete quartic. -/
def quartic (n : ℕ) := n*(n+1)*((3*n+1)*(3*n+2))

/-- Its scaled square root after adding one. -/
def root4 (n : ℕ) := 9*n*(n+1)+1

/-- The observation in the second part of Theorem 6.1. -/
def four (C : ℝ) (X n : ℕ) :=
  rough (erased C X) n*rough (erased C X) (n+1)*
    (rough (erased C X) (3*n+1)*rough (erased C X) (3*n+2))

/-- Positive norm magnitude when s exceeds t. -/
def normK (N s t : ℕ) := t*(s-t)*N^2

/-- Index zero is reserved for the zero coordinate. -/
def level (x : ℕ) := Nat.log 2 (x^2*2)

/-- Reflected polynomial. -/
def reflected (N n : ℕ) := n*(N-n)

/-- Distance of the doubled row from the centre. -/
def radius (N n : ℕ) := 2*n-N+(N-2*n)

/-- Weakly left of the reflection centre, with ties on the left. -/
def side (N n : ℕ) := decide (2*n≤N)

/-- Two orientation bits for the pair of rows. -/
def sides (N : ℕ) (p : ℕ × ℕ) := (side N p.1,side N p.2)

/-- The reflection symmetry has been removed. Only the first row is capped. -/
def reflectPairs (X N : ℕ) (S T : ℕ → ℕ) (Y : ℕ) :=
  {p ∈ collisions (rows X) S T Y | p.1+p.2≠N}

/-- A common divisor bound at polynomial height. -/
def maxTau (X : ℕ) := (range (X^6+1)).sup fun n => n.divisors.card

/-- Explicit loss before passage to an arbitrarily small exponent. -/
def loss (X : ℕ) := 24*maxTau X*(level (4*X)+1)

/-- The two unordered rough factors are seen only through their product. -/
def mirror (C : ℝ) (X N n : ℕ) :=
  rough (erased C X) n*rough (erased C X) (N-n)

/-- A competitor changes the unordered pair. -/
def unresolved (X N : ℕ) (T : ℕ → ℕ) :=
  {n ∈ rows X | ∃ m ∈ rows X,n≠m ∧ n+m≠N ∧ T n=T m}

/-- Primes in a wide band with upper endpoint at most y/2. -/
def band (y : ℝ) :=
  (⌊y/4⌋₊+⌊y/4⌋₊).primesLE \ ⌊exp (log y/32)⌋₊.primesLE

/-- Positive integers in (X,2X] for which the small part is the entire number. -/
def smooth (X : ℕ) (y : ℝ) :=
  {n ∈ rows X | small ⌊y⌋₊.primesLE n=n}

/-- Signed mass on an observation cell. Weights may be included in z. -/
def signed (F : Finset α) (z : α → ℝ) (o : α → β) (b : β) :=
  ∑ a ∈ F with o a=b,z a

/-- Total variation of the signed observation, in the sum convention. -/
def best (F : Finset α) (z : α → ℝ) (o : α → β) :=
  ∑ b ∈ F.image o, |signed F z o b|

/-- Correlation before taking absolute values. -/
def score (F : Finset α) (z : α → ℝ) (o : α → β) (g : β → ℝ) :=
  ∑ a ∈ F,z a*g (o a)

/-- Optimal sign, with positive tie breaking. -/
def decideSign (F : Finset α) (z : α → ℝ) (o : α → β) (b : β) :=
  if signed F z o b<0 then (-1:ℝ) else 1

/-- Three fully labelled small parts, with all exponents. -/
def readers (z : ℝ) (n : ℕ) :=
  (small ⌊z⌋₊.primesLE (n+1),small ⌊z⌋₊.primesLE (3*n+1),small ⌊z⌋₊.primesLE (3*n+2))

/-- A test that uses only the first reading. -/
def firstTest (X : ℕ) (a : ℕ → ℝ) (r : ℕ × ℕ × ℕ) : ℝ :=
  if X<r.1 then a (r.1-1) else 0

/-- The normalized optimum, for any prescribed sign. -/
def prediction (a : ℕ → ℝ) (X : ℕ) (z : ℝ) :=
  best (rows X) a (readers z) / X

/-- Rows recognized from a complete first reading. -/
def revealed (X : ℕ) (z : ℝ) := {n ∈ rows X | X < (readers z n).1}

/-- The sign of the complete integer, distinct from the sign of the
quartic small part in the first experiment. -/
def Lsign (n : ℕ) := (ArithmeticFunction.liouville n:ℝ)

/-- The original observation. -/
def observation (P : Finset ℕ) (M n : ℕ) := (rough P n,n%M)

/-- The joint period for a triple of labelled readings. -/
def period (r : ℕ × ℕ × ℕ) := r.1.lcm (r.2.1.lcm r.2.2)

/-- Two positive readings whose product is at most B. -/
def shortPair (B : ℝ) (p : ℕ × ℕ) := 0<p.1 ∧ 0<p.2 ∧ (p.1:ℝ)*p.2≤B

/-- Rows in a pair cell strictly smaller than W, measured on the
designated set, not on a superset of candidate rows. -/
def few (F : Finset ℕ) (f : ℕ → ℕ × ℕ) (W : ℝ) :=
  {n ∈ F | ((F.filter (fun m => f m=f n)).card:ℝ)<W}

/-- All three readings are proper divisors of their arguments. -/
def incomplete (z : ℝ) (n : ℕ) :=
  (readers z n).1<n+1 ∧ (readers z n).2.1<3*n+1 ∧ (readers z n).2.2<3*n+2

/-- The first and second labelled readings. -/
def pair12 (z : ℝ) (n : ℕ) := ((readers z n).1,(readers z n).2.1)

/-- The first and third labelled readings. -/
def pair13 (z : ℝ) (n : ℕ) := ((readers z n).1,(readers z n).2.2)

/-- The second and third labelled readings. -/
def pair23 (z : ℝ) (n : ℕ) := (readers z n).2

/-- Conditions on a row for the incomplete reading experiment. -/
def criteria (X : ℕ) (z B : ℝ) (n : ℕ) :=
  incomplete z n ∧ X≤period (readers z n) ∧ shortPair B (pair12 z n) ∧
    shortPair B (pair13 z n) ∧ shortPair B (pair23 z n)

/-- No congruence condition modulo 24 is needed in the definition. -/
def accepted (X : ℕ) (z B : ℝ) := {n ∈ rows X | criteria X z B n}

/-- Rows in any of the three small pair cells. -/
def badPairs (F : Finset ℕ) (z W : ℝ) :=
  few F (pair12 z) W ∪ few F (pair13 z) W ∪ few F (pair23 z) W

/-- The absolute entries of a Gram matrix. -/
def entry (N : Finset ℕ) (f : α → ℕ → ℂ) (i j : α) :=
  ‖∑ n ∈ N,f i n*conj (f j n)‖

/-- Basic Fourier character with period one. -/
def wave (x : ℝ) := Complex.exp (Complex.I * ((2*π*x:ℝ):ℂ))

/-- Character at frequency x evaluated on a nonnegative integer. -/
def character (x : ℝ) (n : ℕ) := wave x ^ n

/-- Pairwise spacing at least 1/H inside an interval of length 1/2. -/
def halfSpaced (J : Finset ℝ) (H : ℕ) :=
  ∀ x ∈ J,∀ y ∈ J,x≠y → 1≤H*|x-y| ∧ |x-y|≤1/2

/-- Bin and orientation of the second frequency relative to the first. -/
def slot (H : ℕ) (x y : ℝ) := (⌊H*|x-y|⌋₊,decide (x≤y))

/-- Squared Fourier magnitude with a rational frequency. -/
def energy (N : ℕ) (a : ℕ → ℂ) (x : ℚ) :=
  ‖∑ n ∈ range N,a n*character x n‖^2

/-- Explicit scale cost in the sum of residue variances. -/
def scaleCost (h Q N : ℕ) :=
  4*((N:ℝ)/h+Q*(1+log ((Q:ℝ)^2)))

/-- Nonzero frequencies of a modulus, stored in reduced form. -/
def frequencies (q : ℕ) := (Ico 1 q).image (fun r : ℕ => (r:ℚ)/q)

/-- Only the smallest and largest allowed scales enter the estimate. -/
def moduli (M : Finset ℕ) (h Q : ℕ) :=
  ∀ q ∈ M,0<q ∧ q≤Q ∧ ∀ p : ℕ,p.Prime → p∣q → h≤p

/-- Loss in the additive large sieve averaged over moduli without
small prime factors. -/
def varianceCost (h Q N : ℕ) :=
  (1+log Q)*(Nat.log 2 Q+1:ℝ)*scaleCost h Q N

/-- Count on the residue class r modulo q. -/
def hist (A : Finset ℕ) (q r : ℕ) := ((A.filter (fun n => n%q=r)).card:ℝ)

/-- Complex indicator of a population. -/
def flag (A : Finset ℕ) (n : ℕ) : ℂ := if n∈A then 1 else 0

/-- Squared discrepancy summed over all residue classes, including zero
and the non-units. -/
def variance (A : Finset ℕ) (q : ℕ) :=
  ∑ r ∈ range q,(hist A q r - A.card/(q:ℝ))^2

/-- The complete relation for one invertible product class. -/
def curve (q c : ℕ) := {p ∈ range q ×ˢ range q | p.1*p.2≡c [MOD q]}

/-- Actual count of pairs with the prescribed product residue. -/
def hits (A B : Finset ℕ) (q c : ℕ) :=
  ((A ×ˢ B).filter (fun p => p.1*p.2≡c [MOD q])).card

/-- Absolute deviation of one residue count from its mean. -/
def errorAt (A : Finset ℕ) (q r : ℕ) := |hist A q r - A.card/(q:ℝ)|

/-- Main term for a reduced product class with no normalization of A and B. -/
def expected (A B : Finset ℕ) (q : ℕ) :=
  (q.totient:ℝ) * (A.card/(q:ℝ)*(B.card/(q:ℝ)))

/-- Squared mass of the constant residue histogram. -/
def baseline (A : Finset ℕ) (q : ℕ) := (A.card:ℝ)^2/q

/-- Square root of the aggregate variance bound. -/
def spread (h Q N : ℕ) (A : Finset ℕ) := √(varianceCost h Q N*A.card)

/-- Baseline norm of the constant histograms. -/
def mass (Q : ℕ) (A : Finset ℕ) := √((1+log Q)*(A.card:ℝ)^2)

/-- Telescoping potential for higher prime powers. -/
def potential (n : ℕ) := (log n+2)/(n:ℝ)

/-- L = 1/θ and κ is the exponent of z in the pair-multiplicity claim.
The slack t is split between the width of the bands, the moment and the
exceptional-set saving. -/
def sitePower (κ t : ℝ) := κ+2+5*t

/-- Centre for the exponent of the single omitted prime. -/
def primePower (κ t : ℝ) := 2*sitePower κ t-2*t

/-- Centre of the two factor ranges used in the large sieve. -/
def splitPower (L κ t : ℝ) := (L-primePower κ t)/2

/-- Logarithm to the cutoff base. -/
def exponent (z : ℝ) (n : ℕ) := log n/log z

/-- Conditions on a recorded occurrence. The extra factors f,g may
contain repeated primes. Only their combined logarithm is charged. -/
def marked (X : ℕ) (z L κ t : ℝ) (n a b f g : ℕ) :=
  let r := readers z n
  n∈rows X ∧ 0<a ∧ 0<b ∧ 0<f ∧ 0<g ∧ r.2.1=a*f ∧ r.2.2=b*g ∧
  r.1*a*b ≤ period r ∧
  L-primePower κ t-t/2≤exponent z r.1 ∧ exponent z r.1≤L-primePower κ t+t/2 ∧
  sitePower κ t-t/4≤exponent z a ∧ exponent z a≤sitePower κ t+t/4 ∧
  sitePower κ t-t/4≤exponent z b ∧ exponent z b≤sitePower κ t+t/4

/-- Sum of reciprocal half-integers up to M minus one half. -/
def mid (M : ℕ) := 2*(harmonic (2*M):ℝ)-harmonic M

/-- Common constant of the harmonic asymptote. -/
def coeff := eulerMascheroniConstant+2*log 2

/-- Remainder of the common harmonic term. -/
def bias (M : ℕ) := mid M-log M-coeff

/-- Explicit majorant for the harmonic remainder. -/
def remainder (M : ℕ) := 1/(8*(M:ℝ)^2)

/-- The block indexed by q=k+1 after separating out the first M terms. -/
def block (M k : ℕ) := mid ((k+2)*M) - mid ((k+1)*M)

/-- Continuous limit for the block indexed by k+1. -/
def logBlock (k : ℕ) := log (((k:ℝ)+2)/(k+1))

/-- Loss from using midpoint samples on the block. -/
def gap (M k : ℕ) := bias ((k+1)*M) - bias ((k+2)*M)

/-- Infinite block formula after separating the leading term. -/
def coefficient (M : ℕ) (d : ℕ → ℝ) := mid M+∑' k,d k*block M k

/-- Second coefficient after the common logarithmic term. -/
def correction (d : ℕ → ℝ) := ∑' k,d k*logBlock k

/-- Return probability at even time 2j. -/
def evenReturn (j : ℕ) := (j.centralBinom:ℝ)/4^j

/-- Returns at time k+1. -/
def signGain (k : ℕ) := if k%2=1 then evenReturn ((k+1)/2) else 0

/-- Increment of the expected number of rows in monochromatic cells. -/
def monoGain (k : ℕ) := -(k:ℝ)/2^(k+1)

/-- Error interval at modulus M, measured after subtracting the constant. -/
def accurate (M : ℕ) (value c : ℝ) :=
  0≤value-(log M+coeff+c) ∧ value-(log M+coeff+c)≤1/(4*(M:ℝ)^2)

/-- Prime mark law used in §8. -/
def draw (n p : ℕ) := (n.factorization p:ℝ)*log p/log n

/-- Prime decomposition of a logarithm, with multiplicities. -/
theorem Results.log_identity {n : ℕ} (hn : 0 < n) :
    log n = ∑ p ∈ n.primeFactors, (n.factorization p:ℝ)*log p := by sorry

/-- The two parts recover the input, including zero. -/
theorem Results.parts  (P : Finset ℕ) (n : ℕ) : small P n*rough P n=n := by sorry

/-- Multiplicativity of the retained prime powers. -/
theorem Results.small_mul {n m : ℕ} (P : Finset ℕ) (hn : 0<n) (hm : 0<m) :
    small P (n*m) = small P n*small P m := by sorry

/-- The unlabelled product can be computed after multiplying the forms. -/
theorem Results.rough_mul {n m : ℕ} (P : Finset ℕ) (hn : 0<n) (hm : 0<m) :
    rough P (n*m) = rough P n*rough P m := by sorry

/-- Adding one prime leaves only multiples of this prime in the difference.
The two shorter sums have exactly the same endpoint. -/
theorem Results.moment_rec {P : Finset ℕ} {p : ℕ} (hp : p.Prime) (ha : p∉P) (γ : ℝ) (N : ℕ) :
    moment (insert p P) γ N - moment P γ N =
    tilt γ p*moment (insert p P) γ (N/p) - moment P γ (N/p) := by sorry

/-- A nonasymptotic comparison with the exact geometric-prime model.
Only positivity of the one-prime increment is used. -/
theorem Results.moment_step {P : Finset ℕ} {p : ℕ} {γ K : ℝ} (hp : p.Prime) (ha : p∉P) (hγ : 0≤γ) (hh : γ≤1/2)
    (hk : 0≤K) (h : ∀ N,moment P γ N ≤ K*N) (N : ℕ) :
    moment (insert p P) γ N ≤ (1+excess γ p)*K*N := by sorry

/-- Exact finite Euler product majorant. -/
theorem Results.euler_moment {P : Finset ℕ} {γ : ℝ} (hp : ∀ p ∈ P,Nat.Prime p) (hγ : 0≤γ) (hh : γ≤1/2) (N : ℕ) :
    moment P γ N ≤ (∏ p ∈ P,(1+excess γ p))*N := by sorry

/-- An elementary uniform upper bound on the Euler product. -/
theorem Results.euler_bound {γ v y : ℝ} (hy : 1≤y) (hγ : 0≤γ) (hh : γ≤1/2) (hv : γ*log y≤v) :
    (∏ p ∈ ⌊y⌋₊.primesLE,(1+excess γ p)) ≤ exp (8*exp v*v) := by sorry

/-- First estimate in §2.1 at finite length, uniform for every admissible tilt. -/
theorem Results.uniform_moment {γ v y : ℝ} (hy : 1≤y) (hγ : 0≤γ) (hh : γ≤1/2) (hv : γ*log y≤v) (N : ℕ) :
    moment ⌊y⌋₊.primesLE γ N ≤ exp (8*exp v*v)*N := by sorry

/-- Markov's inequality for the complete dyad, without any distribution or
independence hypothesis on the values of the other forms. -/
theorem Results.tail_bound {C H : ℝ} {X K : ℕ} {f : ℕ → ℕ} (ha : admissible C H X) (hf : form X K f) :
    budget X H (factorCost C H*K) (tail C X f) := by sorry

/-- The signed measure duality in §§1,5 and 7, simultaneously for all
tests on a fixed observation and with a sign-valued maximizer. -/
theorem Results.duality  (F : Finset α) (z : α → ℝ) (o : α → β) :
    IsGreatest {r : ℝ | ∃ g : β → ℝ,(∀ b,|g b|≤1) ∧ r=|score F z o g|} (best F z o) := by sorry

/-- Both the equality endpoint and a noncoprime modulus are allowed. -/
theorem Results.observation_unique {X n m M : ℕ} {P : Finset ℕ} (hn : n∈rows X) (hm : m∈rows X)
    (hl : X≤(rough P n).lcm M) (he : observation P M n=observation P M m) : n=m := by sorry

/-- Elementary midpoint remainder for the logarithm. -/
theorem Results.midpoint {x : ℝ} (hx : 0<x) :
    0≤log (x+1)-log x-2/(2*x+1) ∧
    log (x+1)-log x-2/(2*x+1) ≤ 1/(8*x^2)-1/(8*(x+1)^2) := by sorry

/-- Effective second-order control of 2 H_(2M) - H_M after removing
its leading logarithm and constant. -/
theorem Results.bias_bounds {m : ℕ} (hm : 0<m) : 0≤bias m ∧ bias m≤1/(8*(m:ℝ)^2) := by sorry

/-- Common sign and rate of the error in the block expansion. The
estimate is uniform over every summable score increment sequence
bounded by one, including increments of either sign. -/
theorem Results.correction_rate {M : ℕ} {d : ℕ → ℝ} (hm : 0<M) (hd : ∀ k,|d k|≤1)
    (hs : Summable (fun k => d k*logBlock k)) :
    Summable (fun k => d k*block M k) ∧
    0 ≤ coefficient M d-(log M+coeff+correction d) ∧
    coefficient M d-(log M+coeff+correction d) ≤ 1/(4*(M:ℝ)^2) := by sorry

/-- The increments for the sign decision have finite logarithmic cost. -/
theorem Results.sign_sum  : Summable fun k => signGain k*logBlock k := by sorry

/-- The monochromatic decision increments are summable with the block weights. -/
theorem Results.mono_sum  : Summable fun k => monoGain k*logBlock k := by sorry

/-- Strict ordering of the corrections. In particular the sign certificate
constant is at least minus one half. -/
theorem Results.ordered_constants  :
    -log 2<correction monoGain ∧ correction monoGain<0 ∧ 0<correction signGain := by sorry

/-- The four block coefficients of Theorem 3.2 differ from their
asymptotes by at most 1/(4 M²), all in the same direction. This is an
estimate for the model independently of its transfer to integer cells. -/
theorem Results.decision_coefficients  {M : ℕ} (hm : 0<M) :
    accurate M (2*mid M-mid (2*M)) (-log 2) ∧
    accurate M (coefficient M monoGain) (correction monoGain) ∧
    accurate M (mid M) 0 ∧
    accurate M (coefficient M signGain) (correction signGain) := by sorry

/-- The two integer coefficients displayed for the cofactor alone. -/
theorem Results.integer_constants  : mid 1=2 ∧ 2*mid 1-mid 2=4/3 := by sorry

/-- Difference of two square relations for the same ordered ratio.
The fixed additive shift appears exactly once. -/
theorem Results.determinant {x y z w s t e : ℤ} (h₁ : s*y^2+t*e=t*x^2+s*e) (h₂ : s*w^2+t*e=t*z^2+s*e) :
    s*(x*w-z*y)*(x*w+z*y)=e*(s-t)*(x-z)*(x+z) := by sorry

/-- Separation by an absolute fraction of the root scale. No squarefree
decomposition or unit group is needed, even for a square ratio. -/
theorem Results.separated {x y z w s t e R : ℤ} (hr : 0<R) (he : 0<e)
    (ht : 0<t) (hn : t<s) (hx : R≤x) (hy : R≤y) (hz : R≤z) (hw : R≤w)
    (h₁ : s*y^2+t*e=t*x^2+s*e) (h₂ : s*w^2+t*e=t*z^2+s*e) (h : x≠z) :
    R < e*|x-z| := by sorry

/-- Lemma 6.1 with all logarithmic losses removed. This counts every
ordered pair, works for any exact factorization, and allows every Y. -/
theorem Results.quadratic_bound {F : Finset ℕ} {P U S T : ℕ → ℕ} {k e R A B : ℕ} (hd : squareData F P U k e R A B) (hf : ∀ i ∈ F,P i=S i*T i)
    (Y : ℕ) :
    (collisions F S T Y).card ≤ B*(e*A+1)*Y^2 := by sorry

/-- Lemma 6.1 on all positive dyads, with explicit absolute constant 128
for the quartic. This also counts ordered pairs. -/
theorem Results.quartic_collisions {X : ℕ} (hx : 0<X) (P : Finset ℕ) (Y : ℕ) :
    (collisions (rows X) (fun n => small P (quartic n)) (fun n => rough P (quartic n)) Y).card
    ≤ 128*Y^2 := by sorry

/-- Lemma 6.1 for arbitrary integer intercepts. The constant depends
only on the determinant, once the specified dyad conditions hold. -/
theorem Results.affine_collisions {X a c : ℕ} {b d : ℤ} (ha : 0<a) (hc : 0<c) (hne : (a:ℤ)*d-b*c≠0)
    (hx : 0<X) (hb : 2*b.natAbs≤X) (hd : 2*d.natAbs≤X) (P : Finset ℕ) (Y : ℕ) :
    (collisions (rows X) (fun n => small P (aff a b n*aff c d n))
      (fun n => rough P (aff a b n*aff c d n)) Y).card ≤ 25*(detSq a b c d*5+1)*Y^2 := by sorry

/-- Theorem 6.1, quartic case. Uniqueness against *all* rows in the dyad.
The constant is independent of X for each positive C and H. -/
theorem Results.quartic_reconstruction {C H : ℝ} (hc : 0<C) (hh : 0<H) :
    ∃ K : ℝ, ∀ᶠ X : ℕ in atTop,
      ((ambiguous X (four C X)).card:ℝ) ≤ K*X/(log X)^H := by sorry

/-- Theorem 6.1, arbitrary pair of affine forms. Neither the cofactor of
the second row nor the assignment of primes to sites is given. -/
theorem Results.affine_reconstruction {a c : ℕ} {b d : ℤ} {C H : ℝ} (ha : 0<a) (hc : 0<c) (hne : (a:ℤ)*d-b*c≠0)
    (hC : 0<C) (hh : 0<H) :
    ∃ K : ℝ, ∀ᶠ X : ℕ in atTop,
      ((ambiguous X (two a b c d C X)).card:ℝ) ≤ K*X/(log X)^H := by sorry

/-- In a congruence class for the norm, consecutive smaller coordinates
grow by a factor at least 3/2. The zero coordinate is permitted. -/
theorem Results.integer_gap {s t x y z w c e : ℤ} (he : 0<e) (hc : 0<c) (hc' : c≤s) (hst : t<s)
    (hx : 0≤x) (hxy : x≤y) (hzw : z≤w) (hz : x<z)
    (h₁ : s*y^2+t*e=t*x^2+s*e) (h₂ : s*w^2+t*e=t*z^2+s*e)
    (hd : (s-t)*e ∣ 2*c*(x*w-z*y)) :
    3*x≤2*z := by sorry

/-- Each solution admits two choices of orientation in each coordinate.
The same argument covers a square discriminant and either vanishing root. -/
theorem Results.count_norm {s t N : ℕ} {S : Finset α} {x y : α → ℕ} {tag : α → Bool × Bool} (hst : t<s) (ht : 0<t) (hn : 0<N)
    (hs : ∀ a ∈ S,x a≤N ∧ y a≤N ∧ rel (N^2) s t (x a) (y a))
    (hi : ∀ a ∈ S,∀ b ∈ S, tag a=tag b → x a=x b → y a=y b → a=b) :
    S.card ≤ (normK N s t).divisors.card*((level N+1)*4) := by sorry

/-- Finite estimate uniform in the centre N, the cap and the factorization.
There are no conditions on the prime factors of the removed part. -/
theorem Results.reflect_count {N X Y : ℕ} {S T : ℕ → ℕ} (hx : 24≤X) (h₁ : 3*X≤N) (h₂ : N≤4*X) (hy : Y≤X)
    (hf : ∀ n ∈ rows X,reflected N n=S n*T n) :
    (reflectPairs X N S T Y).card ≤ Y^2*loss X := by sorry

/-- Reflected collision estimate in §6.2, with the cap free and the
exceptional-set quantifiers explicit. The bound applies to ordered pairs. -/
theorem Results.uniform_reflected_count {ε : ℝ} (he : 0<ε) :
    ∀ᶠ X : ℕ in atTop,∀ N,3*X≤N → N≤4*X → ∀ Y ≤ X,
      ∀ S T : ℕ → ℕ,(∀ n ∈ rows X,reflected N n=S n*T n) →
      ((reflectPairs X N S T Y).card:ℝ) ≤ (Y:ℝ)^2 * (X:ℝ)^ε := by sorry

/-- Reflected-product reconstruction in §6.2, with a common constant and
a common threshold for all N in the closed interval [3X,4X]. -/
theorem Results.mirror_reconstruction {C H : ℝ} (hc : 0<C) (hh : 0<H) :
    ∃ K : ℝ,∀ᶠ X : ℕ in atTop, ∀ N,3*X≤N → N≤4*X →
      ((unresolved X N (mirror C X N)).card:ℝ) ≤ K*X/(log X)^H := by sorry

/-- A supply of logarithmic weight on an inner band of the cutoff. -/
theorem Results.band_weight {y : ℝ} (hy : 16≤y) : log y/16 ≤ ∑ p ∈ band y,weight p := by sorry

/-- Explicit positive proportion of smooth numbers on each dyad, using
only factorial estimates. No smooth-number asymptotic is assumed. -/
theorem Results.smooth_density {y : ℝ} (hy : 16≤y) (k X : ℕ)
    (hb : 32*log (2*X)≤(k:ℝ)*log y) :
    X≤(smooth X y).card*k.factorial := by sorry

/-- The first reading can reveal the full neighbour. -/
theorem Results.full_neighbour {z : ℝ} {X n : ℕ} (hn : n∈rows X) (h : X<(readers z n).1) :
    (readers z n).1=n+1 := by sorry

/-- Entirely explicit lower bound from the first coordinate alone.
The single lost row accounts for shifting the endpoint. -/
theorem Results.prediction_lower {X : ℕ} {a : ℕ → ℝ} (ha : ∀ n,0<n → |a n|=1) (hx : 0<X) (z : ℝ) :
    ((smooth X z).card:ℝ) ≤ best (rows X) a (readers z)+1 := by sorry

/-- The revealed part is large enough to predict signs on a fixed power scale. -/
theorem Results.positive_reading {X k : ℕ} {y : ℝ} (hy : 16≤y) (hx : 2*k.factorial≤X)
    (hs : 32*log (2*X)≤(k:ℝ)*log y)
    {f : ℕ → ℝ} (hf : ∀ n,0<n → |f n|=1) :
    1/(2*(k.factorial:ℝ)) ≤ prediction f X y := by sorry

/-- Necessity remains true for any triangular array of signs and for
oscillating cutoffs with no upper bound. -/
theorem Results.necessary {z : ℕ → ℝ} {a : ℕ → ℕ → ℝ} (hz : ∀ᶠ X in atTop,1≤z X)
    (ha : ∀ X n,0<n → |a X n|=1)
    (hp : Tendsto (fun X => prediction (a X) X (z X)) atTop (𝓝 0)) :
    Tendsto (fun X => log (z X)/log X) atTop (𝓝 0) := by sorry

/-- The necessity direction of Theorem 7.1. -/
theorem Results.liouville_necessary {z : ℕ → ℝ} (hz : ∀ᶠ X in atTop,1≤z X)
    (hp : Tendsto (fun X => prediction Lsign X (z X)) atTop (𝓝 0)) :
    Tendsto (fun X => log (z X)/log X) atTop (𝓝 0) := by sorry

/-- Recovery in Theorem 7.2 against every row of the full dyad,
including the exact period X and non-coprime readings. -/
theorem Results.exact_triple {X n m : ℕ} {z : ℝ} (hn : n∈rows X) (hm : m∈rows X) (hl : X≤period (readers z n))
    (he : readers z n=readers z m) : n=m := by sorry

/-- Membership is a function of the observation, even when tested
against the entire dyad. -/
theorem Results.recognizable  (X : ℕ) (z B : ℝ) :
    ∃ R : Finset (ℕ × ℕ × ℕ), ∀ n ∈ rows X, n∈accepted X z B ↔ readers z n∈R := by sorry

/-- For any subset satisfying the product caps and period criterion,
the three exceptional pair sets together have size at most
3 X^(1-(v-u)/2). The population need not be random or typical. -/
theorem Results.pair_ambiguity {u v : ℝ} (hu : 0<u) (hv : u<v) :
    ∀ᶠ X : ℕ in atTop, ∀ z : ℝ,∀ F ⊆ accepted X z ((X:ℝ)^(1-v)),
      ((badPairs F z ((X:ℝ)^u)).card:ℝ) ≤ 3*(X:ℝ)^(1-(v-u)/2) := by sorry

/-- No circular separation across the endpoints is required. Split the
frequencies into two half intervals. -/
theorem Results.large_sieve {H : ℕ} {J : Finset ℝ} (hb : ∀ x ∈ J,0≤x ∧ x≤1) (hs : ∀ x ∈ J,∀ y ∈ J,x≠y → 1≤H*|x-y|)
    (N : ℕ) (a : ℕ → ℂ) :
    (∑ x ∈ J,‖∑ n ∈ range N,a n*character x n‖^2) ≤
      2*((N:ℝ)+H*(1+log H)) * ∑ n ∈ range N,‖a n‖^2 := by sorry

/-- Farey fractions of denominator at most D, without a primitivity
hypothesis on the original representation. Each frequency is counted once. -/
theorem Results.rational_sieve {D : ℕ} (J : Finset ℚ) (hb : ∀ x ∈ J,0≤x ∧ x≤1 ∧ x.den≤D)
    (N : ℕ) (a : ℕ → ℂ) :
    (∑ x ∈ J,energy N a x) ≤ 2*((N:ℝ)+D^2*(1+log ((D:ℝ)^2))) *
      ∑ n ∈ range N,‖a n‖^2 := by sorry

/-- Weighted large sieve, with the minimum allowed denominator tracked. -/
theorem Results.weighted_sieve {h Q : ℕ} {J : Finset ℚ} (hh : 0<h) (hb : ∀ x ∈ J,0≤x ∧ x≤1 ∧ h≤x.den ∧ x.den≤Q)
    (N : ℕ) (a : ℕ → ℂ) :
    ∑ x ∈ J,energy N a x / x.den ≤
      (Nat.log 2 Q+1:ℝ)*(scaleCost h Q N * ∑ n ∈ range N,‖a n‖^2) := by sorry

/-- Energy after collecting aliases of reduced fractions. -/
theorem Results.average_energy {h Q : ℕ} {M : Finset ℕ} (hh : 0<h) (hm : moduli M h Q) (N : ℕ) (a : ℕ → ℂ) :
    (∑ q ∈ M,(∑ x ∈ frequencies q,energy N a x)/q) ≤
      varianceCost h Q N * ∑ n ∈ range N,‖a n‖^2 := by sorry

/-- The second moment of counts modulo q as a sum over frequencies. -/
theorem Results.parseval {A : Finset ℕ} {N q : ℕ} (ha : A⊆range N) (hq : 0<q) :
    ∑ r ∈ range q,energy N (flag A) ((r:ℚ)/q) =
      q * ∑ r ∈ range q,hist A q r^2 := by sorry

/-- Aggregate residue variance with the gain from the smallest prime.
For Q strictly below N by a fixed power and h a positive power, this is
o(N^2) with a power saving. -/
theorem Results.residue_variance {A M : Finset ℕ} {h Q N : ℕ} (hh : 0<h) (hm : moduli M h Q) (ha : A⊆range N) :
    (∑ q ∈ M,variance A q) ≤ varianceCost h Q N*A.card := by sorry

/-- A reduced modular hyperbola has exactly totient many points. -/
theorem Results.curve_size {q c : ℕ} (hq : 0<q) (hc : c.Coprime q) :
    (curve q c).card=q.totient := by sorry

/-- Exact product counts by histograms on the modular hyperbola. -/
theorem Results.hits_formula {q : ℕ} (A B : Finset ℕ) (hq : 0<q) (c : ℕ) :
    (hits A B q c:ℝ)=∑ p ∈ curve q c,hist A q p.1 * hist B q p.2 := by sorry

/-- No factorization or distribution assumption on the populations.
Each modulus has its own target, chosen even after observing the two sets. -/
theorem Results.product_sieve {h Q U V : ℕ} {A B M : Finset ℕ} (hh : 0<h) (hm : moduli M h Q) (ha : A ⊆ range U)
    (hb : B ⊆ range V) (c : ℕ → ℕ) (hc : ∀ q ∈ M,(c q).Coprime q) :
    (∑ q ∈ M, |(hits A B q (c q):ℝ)-expected A B q|) ≤
      spread h Q U A * spread h Q V B + spread h Q U A * mass Q B +
        mass Q A * spread h Q V B := by sorry

/-- Adding a new prime to the modulus reduces the main term by at
least a factor p. -/
theorem Results.additional_prime  (A B : Finset ℕ) {q p : ℕ} (hq : 0<q)
    (hp : p.Prime) (hn : ¬p∣q) :
    expected A B (q*p) ≤ expected A B q / p := by sorry

/-- All prime-power corrections are paid for by a telescoping sum. -/
theorem Results.step_weight {n : ℕ} (hn : 0<n) :
    log (n+1:ℕ)/(n:ℝ) ≤ weight (n+1)+(potential n-potential (n+1)) := by sorry

/-- Effective Mertens bounds with unit leading coefficient. -/
theorem Results.mertens_effective {x : ℝ} (hx : 1≤x) :
    log x - (3+log 2) ≤ ∑ p ∈ ⌊x⌋₊.primesLE,weight p ∧
    (∑ p ∈ ⌊x⌋₊.primesLE,weight p) ≤ log x+log 4 := by sorry

/-- A sharp elementary lower bound on reciprocal prime mass in (x,y]. -/
theorem Results.reciprocal_band {x y : ℝ} (hx : 1≤x) (hxy : x≤y) :
    log y-log x-(3+log 2+log 4) ≤
      log y*∑ p ∈ ⌊y⌋₊.primesLE \ ⌊x⌋₊.primesLE,1/(p:ℝ) := by sorry

/-- An effective lower bound for the reciprocal mass of a prime band. -/
theorem Results.power_supply {u v z : ℝ} (hu : 0<u) (hv : u<v) (hz : 1<z)
    (h : 2*(3+log 2+log 4) ≤ (v-u)*log z) :
    (v-u)/(2*v) ≤ ∑ p ∈ ⌊z^v⌋₊.primesLE \ ⌊z^u⌋₊.primesLE,1/(p:ℝ) := by sorry

/-- Tiny primes can be discarded *before* looking at any marked population. -/
theorem Results.small_average {y : ℝ} (hy : 1≤y) (N : ℕ) :
    (∑ n ∈ Icc 1 N,log (small ⌊y⌋₊.primesLE n)) ≤ 4*N*log y := by sorry

/-- Both marginals are strictly longer than every modulus, including
one extra prime up to z. -/
theorem Results.margins {L κ t : ℝ} (hk : 0<κ) (ht : 0<t) (he : L=6*κ+14+100*t) :
    let b := sitePower κ t
    let P := primePower κ t
    let R := splitPower L κ t
    1<P-t/4 ∧ P+t/4<2*(b-t/4) ∧ 1+2*(b+t/4)<R-t/2 ∧
    b+t/4+(2+t)+(κ+t)<P-t/2 ∧ 2*(b+t/4)+(2+t)+(κ+t)<L ∧
    0<(κ+t)/L ∧ (κ+t)/L<1 := by sorry

/-- Any θ in (0,1/14) and any κ strictly between 0 and (1/θ-14)/6
allow this parameter choice. -/
theorem Results.choose_slack {κ θ : ℝ} (ht : 0<θ) (hk : 0<κ) (hh : κ<(1/θ-14)/6) :
    θ<1/14 ∧ ∃ t : ℝ,0<t ∧ 1/θ=6*κ+14+100*t := by sorry

/-- Numeric implications of the marked construction, with logarithms
expressed in units of log z. -/
theorem Results.mark_exponents {L κ t : ℝ} (hk : 0<κ) (ht : 0<t) (he : L=6*κ+14+100*t)
    {u a b f g : ℝ}
    (hu : L-primePower κ t-t/2≤u) (hu' : u≤L-primePower κ t+t/2)
    (ha : sitePower κ t-t/4≤a) (ha' : a≤sitePower κ t+t/4)
    (hb : sitePower κ t-t/4≤b) (hb' : b≤sitePower κ t+t/4)
    (hf : 0≤f) (hg : 0≤g) (hfg : f+g≤2+t) :
    L<u+a+b ∧ u+(a+f)≤L-(κ+t) ∧ u+(b+g)≤L-(κ+t) ∧
      a+f+(b+g)≤L-(κ+t) := by sorry

/-- Meeting the three product caps strictly below X already ensures
incompleteness. The two extra large prime marks can be omitted. -/
theorem Results.automatic_incomplete {z : ℝ} {X n : ℕ} {B : ℝ} (hn : n∈rows X) (hz : B<X)
    (ha : shortPair B (pair12 z n)) (hb : shortPair B (pair13 z n)) :
    incomplete z n := by sorry

/-- Sufficient conditions on marked prime factors for a row to pass the three-reading test. -/
theorem Results.marked_accepted {L κ t z : ℝ} {X n a b f g : ℕ} (hz : 1<z) (hx : 0<X) (hL : exponent z X=L)
    (hk : 0<κ) (ht : 0<t) (he : L=6*κ+14+100*t)
    (hm : marked X z L κ t n a b f g) (hc : exponent z f + exponent z g ≤ 2+t) :
    n∈accepted X z (z^(L-(κ+t))) := by sorry

/-- Finite density transfer. No assumption of independence of the two
excess factors is used. Every acceptable row is tested on the full dyad. -/
theorem Results.extract_rows {L κ t z : ℝ} {X R : ℕ} {F : Finset α} {n a b f g : α → ℕ} (hz : 1<z) (hx : 0<X) (hL : exponent z X=L)
    (hk : 0<κ) (ht : 0<t) (he : L=6*κ+14+100*t)
    (hm : ∀ i ∈ F,marked X z L κ t (n i) (a i) (b i) (f i) (g i))
    (hmul : ∀ m,(F.filter fun i => n i=m).card≤R)
    (hav : ∑ i ∈ F,(exponent z (f i)+exponent z (g i)) ≤ (2+t/2)*F.card) :
    t/2*F.card ≤ (2+t)*((accepted X z (z^(L-(κ+t)))).card:ℝ)*R := by sorry

/-- Both transfer inequalities of §8, pointwise in the chosen predictor.
Any extra draws can be included in the probability space. -/
theorem Results.transfer  (U D d : Ω → ℝ) (hu : ∀ i, |U i|≤1) (hd : ∀ i, |D i|≤1)
    (ht : ∀ i, |d i|≤1) (hs : MeasurableSet {i | D i≠d i})
    (ha : Integrable (fun i => U i*D i) μ) (hb : Integrable (fun i => U i*d i) μ) :
    |∫ i,U i*D i ∂μ| ≤ |∫ i,U i*d i ∂μ|+2*μ.real {i | D i≠d i} := by sorry

/-- The logarithmically weighted prime draw is a probability distribution. -/
theorem Results.draw_law  {n : ℕ} (hn : 1<n) :
    (∀ p,0≤draw n p) ∧ ∑ p ∈ n.primeFactors,draw n p=1 := by sorry

/-- The quartic sign is the product of the two cofactor signs. -/
theorem Results.sign_product  (P : Finset ℕ) (n : ℕ) :
    Lsign (quartic n) = Lsign (small P (quartic n))*Lsign (rough P (quartic n)) := by sorry

/-- The unlabelled quartic observation predicts any sequence of row signs
with an explicit rate, uniformly over those signs. -/
theorem Results.product_predicts {C H : ℝ} (hc : 0<C) (hh : 0<H) :
    ∃ K : ℝ,∀ᶠ X : ℕ in atTop,∀ a : ℕ → ℝ,(∀ n,0<n → |a n|=1) →
      1-best (rows X) a (four C X)/X ≤ K/(log X)^H := by sorry

end
end RoughParity
end
