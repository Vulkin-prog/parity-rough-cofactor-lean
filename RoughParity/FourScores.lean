module

public import RoughParity.Returns
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! # Four ordered decision corrections -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace RoughParity
@[expose] public section


variable {M : ℕ}

theorem mono_bounds (k : ℕ) : monoGain k≤0 ∧ |monoGain k|≤1 ∧
    -(monoGain k*logBlock k) ≤ (1/2:ℝ)^k/2 := by
  have hn : monoGain k≤0 := div_nonpos_of_nonpos_of_nonneg (by simp) (by positivity)
  refine ⟨hn,?_,?_⟩
  · rw [abs_of_nonpos hn,monoGain,←neg_div,neg_neg,div_le_one (by positivity)]
    exact_mod_cast Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide : 0<2)
      (Nat.le_succ k))
  rw [monoGain,neg_div,neg_mul,neg_neg,one_div,inv_pow,←one_div,pow_succ]
  have hu := mul_le_mul_of_nonneg_left (logBlock_bounds k).2 (Nat.cast_nonneg k)
  have hv : (k:ℝ)*logBlock k≤1 := hu.trans (by field_simp;linarith)
  field_simp
  linarith

theorem mono_sum : Summable fun k => monoGain k*logBlock k := by
  apply Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num)).div_const 2)
  intro k
  rw [Real.norm_eq_abs,abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg
    (mono_bounds k).1 (logBlock_bounds k).1.le)]
  exact (mono_bounds k).2.2

/-- Strict ordering of the corrections. In particular the sign certificate
constant is at least minus one half. -/
theorem ordered_constants :
    -log 2<correction monoGain ∧ correction monoGain<0 ∧ 0<correction signGain := by
  have hn (k) : 0≤-(monoGain k*logBlock k) :=
    neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg (mono_bounds k).1 (logBlock_bounds k).1.le)
  have hs := mono_sum.neg
  have h₁ := hs.tsum_pos hn 1 (by
    have h := (logBlock_bounds 1).1
    norm_num [monoGain]
    linarith)
  rw [tsum_neg] at h₁
  have h₂ := sign_sum.tsum_pos
    (fun k => mul_nonneg (sign_gain_bound k).1 (logBlock_bounds k).1.le) 1
    (mul_pos (by rw [signGain,ite_eq_left (by decide)];exact (return_bounds _).1)
      (logBlock_bounds _).1)
  refine ⟨?_,neg_pos.mp h₁,h₂⟩
  let g (k : ℕ) := (1/2:ℝ)^k/2
  have hg : Summable g :=
    (summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num)).div_const 2
  have hh : ∑' k,g k=1 := by
    unfold g
    rw [tsum_div_const,tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  have ht := (summable_nat_add_iff 1).mpr hs
  have hu := ht.tsum_le_tsum (fun k => (mono_bounds (k+1)).2.2) ((summable_nat_add_iff 1).mpr hg)
  rw [hg.tsum_eq_zero_add] at hh
  rw [←neg_lt_neg_iff,neg_neg,correction,←tsum_neg,hs.tsum_eq_zero_add]
  have hz : g 0=1/2 := by norm_num [g]
  have h₀ : monoGain 0=0 := by norm_num [monoGain]
  rw [h₀,zero_mul,neg_zero,zero_add]
  unfold g at hh hz
  linarith [Real.log_two_gt_d9]

end
end RoughParity
end
