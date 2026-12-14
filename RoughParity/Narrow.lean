module

public import RoughParity.PrimeWeight

/-! # Two-sided effective prime estimates for arbitrarily narrow power bands -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace RoughParity
@[expose] public section


variable {n p : ℕ} {x y : ℝ}

theorem expansion (hn : 0<n) :
    log n.factorial = ∑ p ∈ n.primesLE,(n.factorial.factorization p:ℝ)*log p := by
  rw [log_identity (Nat.factorial_pos _),factorial_primes hn]

theorem weight_lower (hn : 0<n) : log n - 3 ≤ ∑ p ∈ n.primesLE,weight p := by
  have hn' : (0:ℝ)<n := Nat.cast_pos.mpr hn
  have hl := le_sum_log_nat n
  rw [sum_log_eq_log_factorial,expansion hn] at hl
  have hh : (n:ℝ)*log n-n ≤ n*((∑ p ∈ n.primesLE,weight p)+2) := by
    apply hl.trans
    apply le_trans _ (mul_le_mul_of_nonneg_left (all_powers hn) hn'.le)
    rw [mul_sum]
    apply sum_le_sum
    intro p hp
    have hp' := (Nat.mem_primesLE.mp hp).2
    have hd := (Nat.mul_le_mul_left _ (Nat.factorization_factorial_le_div_pred hp' n)).trans
      (Nat.mul_div_le n (p-1))
    rw [←mul_div_assoc,le_div_iff₀ (Nat.cast_pos.mpr (by have := hp'.one_lt;omega) :
      (0:ℝ)<(p-1:ℕ)),mul_comm _ (↑(p-1:ℕ):ℝ),←mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hd) (log_natCast_nonneg p)
  apply le_of_mul_le_mul_left _ hn'
  linarith

theorem weight_upper (hn : 0<n) : (∑ p ∈ n.primesLE,weight p) ≤ log n+log 4 := by
  have hn' : (0:ℝ)<n := Nat.cast_pos.mpr hn
  have hh : (n:ℝ)*(∑ p ∈ n.primesLE,weight p) ≤ log n.factorial + Chebyshev.theta n := by
    rw [expansion hn,Chebyshev.theta_eq_sum_primesLE_log,mul_sum,←sum_add_distrib]
    apply sum_le_sum
    intro p h
    have hp := (Nat.mem_primesLE.mp h).2
    have hd := (Nat.lt_mul_div_succ n hp.pos).le.trans
      (Nat.mul_le_mul_left p (Nat.add_le_add_right (first_power hp) 1))
    rw [weight,←mul_div_assoc,mul_div_right_comm,←add_one_mul]
    apply mul_le_mul_of_nonneg_right _ (log_natCast_nonneg p)
    rw [div_le_iff₀ (Nat.cast_pos.mpr hp.pos),mul_comm]
    exact_mod_cast hd
  have ht := log_le_log (Nat.cast_pos.mpr (Nat.factorial_pos n))
    (show (n.factorial:ℝ) ≤ (n:ℝ)^n by exact_mod_cast Nat.factorial_le_pow n)
  rw [log_pow] at ht
  apply le_of_mul_le_mul_left _ hn'
  linarith [Chebyshev.theta_le_log4_mul_x hn'.le]

/-- Effective Mertens bounds with unit leading coefficient. -/
theorem mertens_effective (hx : 1≤x) :
    log x - (3+log 2) ≤ ∑ p ∈ ⌊x⌋₊.primesLE,weight p ∧
    (∑ p ∈ ⌊x⌋₊.primesLE,weight p) ≤ log x+log 4 := by
  have hn := Nat.floor_pos.mpr hx
  have hn' := Nat.cast_pos (α:=ℝ) |>.mpr hn
  have ht : x≤2*(⌊x⌋₊:ℝ) := by
    linarith [Nat.lt_floor_add_one x,show (1:ℝ)≤⌊x⌋₊ by exact_mod_cast hn]
  have hl := log_le_log (by linarith : 0<x) ht
  rw [log_mul (by norm_num) hn'.ne'] at hl
  exact ⟨by linarith [weight_lower hn],(weight_upper hn).trans
    (add_le_add (log_le_log hn' (Nat.floor_le (by linarith))) le_rfl)⟩

end
end RoughParity
end
