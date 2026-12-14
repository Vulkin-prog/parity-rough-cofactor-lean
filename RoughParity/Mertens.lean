module

public import RoughParity.BasisData
/- Adapted from shifted-cofactor-cancellation-lean, ShiftedCofactor/Mertens.lean, by Brice Pouly.
   Apache-2.0, commit 1cf908182fd8483026562e02e13925dc1368c213. See docs/reuse.json. -/

public import RoughParity.Square

/-! # A factorial bound and elementary Mertens estimates -/
open Finset
open scoped Classical
noncomputable section
namespace RoughParity
public section

variable {x y u v d m n k z p a b h j s : ℕ} {r t X Y : ℝ}

open Real Filter
open scoped Topology
variable {D A η c B L : ℝ} {P F G : Finset ℕ} {f : ℕ →* ℝ}

theorem log_identity (hn : 0 < n) :
    log n = ∑ p ∈ n.primeFactors, (n.factorization p:ℝ)*log p := by
  have he : (n:ℝ)=∏ p ∈ n.primeFactors, (p:ℝ)^n.factorization p := by
    exact_mod_cast Nat.prod_primeFactors_pow_factorization hn.ne'
  have hp (p) (h : p ∈ n.primeFactors) : (p:ℝ)^n.factorization p ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.pos_of_mem_primeFactors h).ne')
  exact (congrArg log he).trans (by rw [log_prod hp];simp_rw [log_pow])

theorem first_power (hp : p.Prime) : n/p ≤ n.factorial.factorization p := by
  rw [Nat.factorization_factorial hp (b:=Nat.log p n+2) (by omega)]
  simpa using single_le_sum (f:=fun i => n/p^i) (fun _ _ => Nat.zero_le _)
    (show 1 ∈ Ico 1 (Nat.log p n+2) by simp)

theorem log_prime_sum_nat (hn : 0<n) : (∑ p ∈ n.primesLE,weight p) ≤ 2*log n := by
  have hn' : (0:ℝ)<n := Nat.cast_pos.mpr hn
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<n/2 by positivity)
  rw [mul_sum]
  calc
    _ ≤ ∑ p ∈ n.primesLE, (n.factorial.factorization p:ℝ)*log p := by
      apply sum_le_sum
      intro p h
      obtain ⟨hp,hq⟩ := Nat.mem_primesLE.mp h
      have ht : n ≤ 2*(n.factorial.factorization p)*p := by
        have hu : 1 ≤ n/p := Nat.div_pos hp hq.pos
        apply (Nat.lt_mul_div_succ n hq.pos).le.trans
        rw [mul_comm p]
        exact Nat.mul_le_mul_right _ (by have := first_power (n:=n) hq;omega)
      have hq' : (0:ℝ) < p := Nat.cast_pos.mpr hq.pos
      rw [weight,← mul_div_assoc,mul_div_right_comm]
      apply mul_le_mul_of_nonneg_right _ (log_natCast_nonneg _)
      rw [div_le_iff₀ hq']
      linarith [show (n:ℝ) ≤ 2*(n.factorial.factorization p)*p by exact_mod_cast ht]
    _ ≤ log n.factorial := by
      rw [log_identity (Nat.factorial_pos n)]
      apply sum_le_sum_of_subset_of_nonneg
      · intro p h
        obtain ⟨hp,hq⟩ := Nat.mem_primesLE.mp h
        exact Nat.mem_primeFactors.mpr ⟨hq,Nat.dvd_factorial hq.pos hp,n.factorial_ne_zero⟩
      · intros;exact mul_nonneg (Nat.cast_nonneg _) (log_natCast_nonneg _)
    _ ≤ _ := by
      have ht := log_le_log (Nat.cast_pos.mpr (Nat.factorial_pos n))
        (show (n.factorial:ℝ) ≤ (n:ℝ)^n by exact_mod_cast Nat.factorial_le_pow n)
      rw [log_pow] at ht
      linarith

theorem log_prime_sum (hx : 1≤X) :
    (∑ p ∈ ⌊X⌋₊.primesLE, weight p) ≤ 2*log X := by
  have hh := Nat.floor_pos.mpr hx
  exact (log_prime_sum_nat hh).trans (mul_le_mul_of_nonneg_left
    (log_le_log (Nat.cast_pos.mpr hh) (Nat.floor_le (by linarith))) (by norm_num))

end
end RoughParity
end
