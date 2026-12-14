module

public import RoughParity.Marks

/-! # An elementary explicit density in every power-smooth dyad -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace RoughParity
@[expose] public section


variable {X k : ℕ} {y : ℝ}

theorem marks_lower (hy : 16≤y) (hx : y<2*X)
    (hb : 32*log (2*X)≤(k+1:ℝ)*log y)
    (ih : ∀ N : ℕ,32*log (2*N)≤(k:ℝ)*log y → N≤(smooth N y).card*k.factorial) :
    (X:ℝ)*log y/32 ≤ (∑ p ∈ band y,log p*(smooth (X/p) y).card)*k.factorial := by
  calc
    _ = X/2*(log y/16) := by ring
    _ ≤ X/2*∑ p ∈ band y,weight p :=
      mul_le_mul_of_nonneg_left (band_weight hy) (by positivity)
    _ ≤ _ := by
      rw [mul_sum,sum_mul]
      apply sum_le_sum
      intro p h
      obtain ⟨hp,hpx,_,hl⟩ := band_spec hy hx h
      have hpp : 0<(p:ℝ) := Nat.cast_pos.mpr hp.pos
      have hh := ih (X/p) (shorter_length hp.pos hpx hl hb)
      rw [mul_assoc]
      have he : (X:ℝ)/2*weight p=log p*(X/(2*(p:ℝ))) := by
        unfold weight
        field_simp
      rw [he]
      exact mul_le_mul_of_nonneg_left
        ((half_interval hp.pos hpx).trans (by exact_mod_cast hh)) (log_natCast_nonneg p)

/-- Explicit positive proportion of smooth numbers on each dyad, using
only factorial estimates. No smooth-number asymptotic is assumed. -/
theorem smooth_density (hy : 16≤y) (k X : ℕ)
    (hb : 32*log (2*X)≤(k:ℝ)*log y) :
    X≤(smooth X y).card*k.factorial := by
  induction k generalizing X with
  | zero =>
    have hg : 2*(X:ℝ)≤y := by
      by_contra! h
      have := log_pos (show (1:ℝ)<2*X by linarith)
      norm_num at hb
      linarith
    simp [full_dyad hg]
  | succ k ih =>
    by_cases hx : 2*(X:ℝ)≤y
    · rw [full_dyad hx]
      exact Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)
    push_cast at hb
    have hl := (marks_lower hy (lt_of_not_ge hx) hb ih).trans
      (mul_le_mul_of_nonneg_right (marks_upper hy (lt_of_not_ge hx)) (Nat.cast_nonneg _))
    have hu := mul_le_mul_of_nonneg_left hb (show (0:ℝ)≤(smooth X y).card*k.factorial by positivity)
    rw [Nat.factorial_succ]
    apply Nat.cast_le (α:=ℝ) |>.mp
    apply le_of_mul_le_mul_right _ (log_pos (by linarith : 1<y))
    push_cast
    linarith

end
end RoughParity
end
