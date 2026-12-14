module

public import RoughParity.BasisData
public import RoughParity.Reading

/-! # Subpolynomial cutoff is necessary for every sequence of signs -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace RoughParity
public section


variable {X k : ℕ} {y ε : ℝ} {z : ℕ → ℝ} {a : ℕ → ℕ → ℝ}

theorem positive_reading (hy : 16≤y) (hx : 2*k.factorial≤X)
    (hs : 32*log (2*X)≤(k:ℝ)*log y)
    {f : ℕ → ℝ} (hf : ∀ n,0<n → |f n|=1) :
    1/(2*(k.factorial:ℝ)) ≤ prediction f X y := by
  have hk := k.factorial_pos
  have hx' : 0<X := by omega
  have h₁ := prediction_lower hf hx' y
  have h₂ : (X:ℝ) ≤ (smooth X y).card*k.factorial := by exact_mod_cast smooth_density hy _ _ hs
  have h₃ : 2*(k.factorial:ℝ) ≤ (X:ℝ) := by exact_mod_cast hx
  rw [prediction,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg k.factorial)]

theorem power_criterion (he : 0<ε) (hk : 64/ε<(k:ℝ))
    (hx : 2≤X) (hl : log 16/ε ≤ log X) (hy : 1≤y)
    (hb : ε≤log y/log X) :
    16≤y ∧ 32*log (2*X)≤(k:ℝ)*log y := by
  have hx' : (2:ℝ)≤X := by exact_mod_cast hx
  have hl' := log_pos (show 1<(X:ℝ) by linarith)
  rw [le_div_iff₀ hl'] at hb
  rw [div_le_iff₀ he] at hl
  rw [div_lt_iff₀ he] at hk
  refine ⟨(log_le_log_iff (by norm_num) (by linarith : 0<y)).mp (by linarith),?_⟩
  rw [log_mul (by norm_num) (by positivity)]
  linarith [log_le_log (by norm_num) hx',mul_lt_mul_of_pos_right hk hl',
    mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg k)]

/-- Necessity remains true for any triangular array of signs and for
oscillating cutoffs with no upper bound. -/
theorem necessary (hz : ∀ᶠ X in atTop,1≤z X)
    (ha : ∀ X n,0<n → |a X n|=1)
    (hp : Tendsto (fun X => prediction (a X) X (z X)) atTop (𝓝 0)) :
    Tendsto (fun X => log (z X)/log X) atTop (𝓝 0) := by
  rw [tendsto_order]
  constructor
  · intro b hb
    filter_upwards [hz] with X hy
    exact hb.trans_le (div_nonneg (log_nonneg hy) (log_natCast_nonneg _))
  intro ε he
  obtain ⟨k,hk⟩ := exists_nat_gt (64/ε)
  have hg : Tendsto (fun X : ℕ => log X) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ht := k.factorial_pos
  filter_upwards [hz,eventually_ge_atTop 2,eventually_ge_atTop (2*k.factorial),
    hg.eventually (eventually_ge_atTop (log 16/ε)),
    hp.eventually (gt_mem_nhds (by positivity : (0:ℝ)<1/(2*k.factorial)))]
    with X hy hx hx' hl hb
  by_contra! h
  obtain ⟨hy',hs⟩ := power_criterion he hk hx hl hy h
  exact (not_lt_of_ge (positive_reading hy' hx' hs (ha X))) hb

theorem sign_abs {n : ℕ} (hn : 0<n) : |Lsign n|=1 := by
  simp [Lsign,ArithmeticFunction.liouville_apply hn.ne',abs_pow]

/-- The necessity direction of Theorem 7.1. -/
theorem liouville_necessary (hz : ∀ᶠ X in atTop,1≤z X)
    (hp : Tendsto (fun X => prediction Lsign X (z X)) atTop (𝓝 0)) :
    Tendsto (fun X => log (z X)/log X) atTop (𝓝 0) :=
  necessary (a:=fun _ => Lsign) hz (fun _ _ h => sign_abs h) hp

end
end RoughParity
end
