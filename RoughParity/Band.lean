module

public import RoughParity.BasisData
public import RoughParity.Tail

/-! # A lower bound for the mass of one wide band of primes -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace RoughParity
public section


variable {n p X : ℕ} {y : ℝ}

theorem power_ceiling (hp : p.Prime) (n : ℕ) :
    p * n.factorial.factorization p ≤ 2*n := by
  have hb := (Nat.mul_le_mul_left _ (Nat.factorization_factorial_le_div_pred hp n)).trans
    (Nat.mul_div_le n (p-1))
  calc
    _ ≤ 2*(p-1)*n.factorial.factorization p :=
      Nat.mul_le_mul_right _ (by have := hp.two_le;omega)
    _ ≤ _ := by rw [mul_assoc];exact Nat.mul_le_mul_left 2 hb

theorem factorial_weight (n : ℕ) :
    log n.factorial ≤ 2*n*(∑ p ∈ n.primesLE,weight p) := by
  rw [log_identity (Nat.factorial_pos _),mul_sum]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (s:=n.factorial.primeFactors) (t:=n.primesLE) (f:=fun p => 2*(n:ℝ)*weight p)
    (fun p h => by
      obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp h
      exact Nat.mem_primesLE.mpr ⟨(Nat.Prime.dvd_factorial hp).mp hd,hp⟩)
    (fun p _ _ => mul_nonneg (by positivity)
      (div_nonneg (log_natCast_nonneg _) (Nat.cast_nonneg _))))
  apply sum_le_sum
  intro p h
  have hp := (Nat.mem_primeFactors.mp h).1
  have hp' : (0:ℝ)<p := Nat.cast_pos.mpr hp.pos
  unfold weight
  rw [←mul_div_assoc,le_div_iff₀ hp',mul_comm _ (p:ℝ),←mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast power_ceiling hp n) (log_natCast_nonneg p)

/-- The factorial of 2m supplies a positive lower bound on the prime weight. -/
theorem half_factorial (hm : 0<n) :
    log ((n:ℝ)+1) ≤ 4*∑ p ∈ (n+n).primesLE,weight p := by
  have hl : (n+1)^n ≤ (n+n).factorial :=
    (Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)).trans Nat.factorial_mul_pow_le_factorial
  have ht := (log_le_log (by positivity : (0:ℝ)<((n:ℝ)+1)^n)
    (by exact_mod_cast hl : ((n:ℝ)+1)^n≤(n+n).factorial)).trans (factorial_weight _)
  rw [log_pow,Nat.cast_add] at ht
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hm : (0:ℝ)<n)
  linarith

theorem band_weight (hy : 16≤y) : log y/16 ≤ ∑ p ∈ band y,weight p := by
  let m := ⌊y/4⌋₊
  have hm : 0<m := Nat.floor_pos.mpr (by linarith)
  have hl : y ≤ ((m:ℝ)+1)^2 := by
    have h : y/4 < (m:ℝ)+1 := Nat.lt_floor_add_one _
    nlinarith
  have h₁ := log_le_log (by linarith : 0<y) hl
  rw [log_pow] at h₁
  have h₂ := half_factorial hm
  have h₃ := log_prime_sum (one_le_exp_iff.mpr
    (by have := log_nonneg (show 1≤y by linarith);linarith : 0≤log y/32))
  rw [log_exp] at h₃
  have h₄ : (∑ p ∈ (m+m).primesLE,weight p) ≤ (∑ p ∈ band y,weight p) +
      ∑ p ∈ ⌊exp (log y/32)⌋₊.primesLE,weight p := by
    rw [←sum_inter_add_sum_sdiff (m+m).primesLE ⌊exp (log y/32)⌋₊.primesLE weight,add_comm]
    exact add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg inter_subset_right
      (fun p _ _ => div_nonneg (log_natCast_nonneg _) (Nat.cast_nonneg _)))
  norm_num at h₁
  linarith

end
end RoughParity
end
