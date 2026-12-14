module

public import RoughParity.ReflectCount
public import RoughParity.P1.Arithmetic.DivisorSubpolynomial

/-! # Subpower loss uniform over every cap and centre -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace RoughParity
@[expose] public section


open PaperP1
variable {ε : ℝ}

theorem tau_bound (he : 0<ε) :
    ∀ᶠ X : ℕ in atTop, (maxTau X:ℝ) ≤ (X:ℝ)^ε := by
  obtain ⟨M,hm⟩ := DivisorSubpolynomial.card_divisors_le_rpow_eventually 6 ε he
  filter_upwards [eventually_ge_atTop M] with X hx
  unfold maxTau
  obtain ⟨n,hn,h⟩ := exists_mem_eq_sup (range (X^6+1)) (by simp)
    (fun n => n.divisors.card)
  rw [h]
  exact hm X hx n (Nat.le_of_lt_succ (mem_range.mp hn))

theorem level_bound (he : 0<ε) :
    ∀ᶠ X : ℕ in atTop, 24*((level (4*X):ℝ)+1) ≤ (X:ℝ)^ε := by
  have h₂ := log_pos (by norm_num : (1:ℝ)<2)
  obtain ⟨M,hm⟩ := LogarithmicWordPowers.polynomial_factor_le_rpow_eventually
    (3/log 2+1) (by positivity) 24 1 ε he
  have hg : Tendsto (fun X : ℕ => log X) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop M,eventually_ge_atTop 32,
    hg.eventually (eventually_ge_atTop 1)] with X hx hx' hl
  have hp : (4*X)^2*2 ≤ X^3 := by
    exact (show (4*X)^2*2=32*X^2 by ring).trans_le
      ((Nat.mul_le_mul_right _ hx').trans_eq (by ring))
  have ht := DivisorSubpolynomial.binary_log_le_polynomial_log (by positivity) hp
  have hn := hm X hx (level (4*X)) (by
    unfold level
    push_cast at ht ⊢
    linarith)
  rw [pow_one] at hn
  exact (le_abs_self _).trans hn

theorem loss_bound (he : 0<ε) :
    ∀ᶠ X : ℕ in atTop, (loss X:ℝ) ≤ (X:ℝ)^ε := by
  have h : 0<ε/2 := by positivity
  filter_upwards [tau_bound h,level_bound h,eventually_gt_atTop 0] with X ht hl hx
  have hu := mul_le_mul ht hl (by positivity) (by positivity)
  rw [←Real.rpow_add (by positivity : (0:ℝ)<X),add_halves] at hu
  unfold loss
  push_cast
  linarith

/-- Reflected collision estimate in §6.2, with the cap free and the
exceptional-set quantifiers explicit. The bound applies to ordered pairs. -/
theorem uniform_reflected_count (he : 0<ε) :
    ∀ᶠ X : ℕ in atTop,∀ N,3*X≤N → N≤4*X → ∀ Y ≤ X,
      ∀ S T : ℕ → ℕ,(∀ n ∈ rows X,reflected N n=S n*T n) →
      ((reflectPairs X N S T Y).card:ℝ) ≤ (Y:ℝ)^2 * (X:ℝ)^ε := by
  filter_upwards [loss_bound he,eventually_ge_atTop 24] with X hl hx
  intro N h₁ h₂ Y hy S T hf
  apply (Nat.cast_le.mpr (reflect_count hx h₁ h₂ hy hf) : (_:ℝ)≤_).trans
  rw [Nat.cast_mul,Nat.cast_pow]
  exact mul_le_mul_of_nonneg_left hl (by positivity)

end
end RoughParity
end
