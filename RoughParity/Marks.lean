module

public import RoughParity.Smooth

/-! # Counting the weighted prime marks in two orders -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace RoughParity
@[expose] public section


variable {X p n k : ℕ} {y : ℝ}

theorem prime_log_bound (hn : 0<n) :
    (∑ p ∈ n.primeFactors,log p) ≤ log n := by
  rw [log_identity hn]
  apply sum_le_sum
  intro p h
  rw [←Nat.support_factorization,Finsupp.mem_support_iff] at h
  exact le_mul_of_one_le_left (log_natCast_nonneg _) (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h)

theorem marks_upper (hy : 16≤y) (hx : y<2*X) :
    (∑ p ∈ band y, log p*(smooth (X/p) y).card) ≤ (smooth X y).card*log (2*X) := by
  calc
    _ ≤ ∑ p ∈ band y,log p * ((smooth X y).filter (p ∣ ·)).card := by
      apply sum_le_sum
      intro p h
      obtain ⟨hp,_,hp',_⟩ := band_spec hy hx h
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (marked_injection hp.pos hp' X))
        (log_natCast_nonneg _)
    _ = ∑ p ∈ band y, ∑ n ∈ smooth X y, if p∣n then log p else 0 := by
      apply sum_congr rfl
      intro p _
      rw [←sum_filter]
      simp [mul_comm]
    _ ≤ ∑ _n ∈ smooth X y,log (2*X) := by
      rw [sum_comm]
      apply sum_le_sum
      intro n h
      obtain ⟨hl,hu⟩ := mem_Ioc.mp (mem_filter.mp h).1
      have hn : 0<n := by omega
      rw [←sum_filter]
      have hh : (band y).filter (·∣n) ⊆ n.primeFactors := by
        intro p h
        obtain ⟨hm,hd⟩ := mem_filter.mp h
        exact Nat.mem_primeFactors.mpr ⟨(band_spec hy hx hm).1,hd,hn.ne'⟩
      exact (sum_le_sum_of_subset_of_nonneg hh (fun p _ _ => log_natCast_nonneg p)).trans
        ((prime_log_bound hn).trans (log_le_log (Nat.cast_pos.mpr hn) (by exact_mod_cast hu)))
    _ = _ := by simp

theorem shorter_length (hp : 0<p) (hpx : p≤X) (h : log y/32<log p)
    (hb : 32*log (2*X)≤(k+1:ℝ)*log y) :
    32*log (2*(X/p:ℕ))≤(k:ℝ)*log y := by
  have hp' := Nat.div_pos hpx hp
  have hh : (p:ℝ)*(2*(X/p:ℕ))≤2*X := by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.mul_div_le X p) (by norm_num)
  have hh' := log_le_log (by positivity) hh
  rw [log_mul (by positivity) (by positivity)] at hh'
  linarith

theorem half_interval (hp : 0<p) (hx : p≤X) :
    (X:ℝ)/(2*p) ≤ (X/p:ℕ) := by
  have h := Nat.div_pos hx hp
  have he := Nat.lt_mul_div_succ X hp
  have hl : X≤(X/p)*(2*p) := by nlinarith
  rw [div_le_iff₀ (by positivity : (0:ℝ)<2*p)]
  exact_mod_cast hl

end
end RoughParity
end
