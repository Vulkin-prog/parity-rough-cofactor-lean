module

public import RoughParity.BasisData
public import RoughParity.Cauchy

/-! # Aggregate distribution of products on rough moduli -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace RoughParity
public section


variable {h Q U V : ℕ} {A B M : Finset ℕ}

theorem baseline_bound (A : Finset ℕ) (hm : moduli M h Q) :
    (∑ q ∈ M,baseline A q) ≤ (1+log Q)*(A.card:ℝ)^2 := by
  have he := multiples_price (d:=1) (M:=M) (Q:=Q) (by decide)
    (fun q hq => ⟨(hm q hq).1,(hm q hq).2.1,one_dvd _⟩)
  rw [Nat.cast_one,div_one] at he
  apply le_trans _ (mul_le_mul_of_nonneg_right he (sq_nonneg (A.card:ℝ)))
  rw [sum_mul]
  exact sum_le_sum fun q _ => by rw [baseline,div_eq_inv_mul]

/-- No factorization or distribution assumption on the populations.
Each modulus has its own target, chosen even after observing the two sets. -/
theorem product_sieve (hh : 0<h) (hm : moduli M h Q) (ha : A ⊆ range U)
    (hb : B ⊆ range V) (c : ℕ → ℕ) (hc : ∀ q ∈ M,(c q).Coprime q) :
    (∑ q ∈ M, |(hits A B q (c q):ℝ)-expected A B q|) ≤
      spread h Q U A * spread h Q V B + spread h Q U A * mass Q B +
        mass Q A * spread h Q V B := by
  have hu : (∑ q ∈ M,√(variance A q)^2) ≤ varianceCost h Q U*A.card := by
    simp_rw [sq_sqrt (variance_nn _ _)]
    exact residue_variance hh hm ha
  have hv : (∑ q ∈ M,√(variance B q)^2) ≤ varianceCost h Q V*B.card := by
    simp_rw [sq_sqrt (variance_nn _ _)]
    exact residue_variance hh hm hb
  have hw (F : Finset ℕ) : (∑ q ∈ M,√(baseline F q)^2) ≤ (1+log Q)*(F.card:ℝ)^2 := by
    have hn (q) : 0≤baseline F q := by unfold baseline;positivity
    simp_rw [sq_sqrt (hn _)]
    exact baseline_bound F hm
  apply (sum_le_sum (s:=M) (fun q hq => product_error A B (hm _ hq).1 (hc q hq))).trans
  rw [sum_add_distrib,sum_add_distrib]
  exact add_le_add (add_le_add (finite_cs _ _ _ hu hv) (finite_cs _ _ _ hu (hw B)))
    (finite_cs _ _ _ (hw A) hv)

/-- Adding a new prime to the modulus reduces the main term by at
least a factor p. -/
theorem additional_prime (A B : Finset ℕ) {q p : ℕ} (hq : 0<q)
    (hp : p.Prime) (hn : ¬p∣q) :
    expected A B (q*p) ≤ expected A B q / p := by
  have h : q.Coprime p := (hp.coprime_iff_not_dvd.mpr hn).symm
  have h₁ := hp.pos
  rw [expected,expected,Nat.totient_mul h,Nat.cast_mul,Nat.cast_mul]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (Nat.totient_le p) : (p.totient:ℝ)≤p) (Nat.cast_nonneg _))
      (by positivity)).trans
  apply le_of_eq
  field_simp

end
end RoughParity
end
