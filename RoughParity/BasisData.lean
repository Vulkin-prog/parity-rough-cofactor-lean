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

The definitions are repeated in the independent statement file. This module
keeps the import order and compiler-generated proof names consistent.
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

end
end RoughParity
end
