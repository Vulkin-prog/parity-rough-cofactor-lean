module

public import RoughParity.BasisData
public import RoughParity.Moment

/-! # A sharp Euler majorant by induction on the length of the interval -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace RoughParity
public section


variable {P : Finset ℕ} {p N : ℕ} {γ v t K : ℝ}

theorem tilt_bounds (hp : p.Prime) (hγ : 0≤γ) (hh : γ≤1/2) :
    1 ≤ tilt γ p ∧ tilt γ p ≤ 3/4*p := by
  have hp' : (2:ℝ)≤p := by exact_mod_cast hp.two_le
  have h₀ := log_natCast_nonneg p
  have ht : 1 ≤ tilt γ p := one_le_exp_iff.mpr (mul_nonneg hγ h₀)
  have ht' : tilt γ p * tilt γ p ≤ p := by
    rw [tilt,←exp_add]
    exact (exp_le_exp.mpr (show γ*log p+γ*log p≤log p by nlinarith)).trans
      (exp_log (by linarith : (0:ℝ)<p)).le
  exact ⟨ht,by nlinarith⟩

theorem local_identity (hp : p.Prime) (hγ : 0≤γ) (hh : γ≤1/2) :
    0 ≤ excess γ p ∧ (tilt γ p-1)+tilt γ p*excess γ p = p*excess γ p := by
  obtain ⟨h₁,h₂⟩ := tilt_bounds hp hγ hh
  have hd : 0 < (p:ℝ)-tilt γ p := by linarith
  unfold excess
  refine ⟨div_nonneg (by linarith) hd.le,?_⟩
  field_simp
  ring

/-- A nonasymptotic comparison with the exact geometric-prime model.
Only positivity of the one-prime increment is used. -/
theorem moment_step (hp : p.Prime) (ha : p∉P) (hγ : 0≤γ) (hh : γ≤1/2)
    (hk : 0≤K) (h : ∀ N,moment P γ N ≤ K*N) (N : ℕ) :
    moment (insert p P) γ N ≤ (1+excess γ p)*K*N := by
  obtain ⟨hu,he⟩ := local_identity hp hγ hh
  have ht := (tilt_bounds hp hγ hh).1
  suffices hg : ∀ n,moment (insert p P) γ n-moment P γ n ≤ excess γ p*K*n by
    linarith [hg N,h N]
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n=0
    · simp [hn,moment]
    have hd := ih (n/p) (Nat.div_lt_self (Nat.pos_of_ne_zero hn) hp.one_lt)
    rw [moment_rec hp ha]
    calc
      _ = (tilt γ p-1)*moment P γ (n/p)+
          tilt γ p*(moment (insert p P) γ (n/p)-moment P γ (n/p)) := by ring
      _ ≤ (tilt γ p-1)*(K*(n/p:ℕ))+tilt γ p*(excess γ p*K*(n/p:ℕ)) :=
        add_le_add (mul_le_mul_of_nonneg_left (h _) (by linarith))
          (mul_le_mul_of_nonneg_left hd (by linarith))
      _ = (tilt γ p-1+tilt γ p*excess γ p)*K*(n/p:ℕ) := by ring
      _ = excess γ p*K*(p*(n/p:ℕ)) := by rw [he];ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (by exact_mod_cast Nat.mul_div_le n p) (mul_nonneg hu hk)

end
end RoughParity
end
