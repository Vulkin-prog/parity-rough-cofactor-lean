module

public import RoughParity.Midpoint

/-! # The common finite-modulus correction and its uniform remainder -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace RoughParity
@[expose] public section


variable {m n : ℕ}

theorem bias_limit : Tendsto bias atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop.2 fun a => (eventually_ge_atTop a).mono fun n hn => by omega
  have h := (((tendsto_harmonic_sub_log.comp ht).const_mul 2).sub
    tendsto_harmonic_sub_log).sub_const eulerMascheroniConstant
  rw [show 2*eulerMascheroniConstant-eulerMascheroniConstant-eulerMascheroniConstant=0 by ring] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Function.comp_apply,bias,mid,coeff,Nat.cast_mul,Nat.cast_ofNat]
  rw [log_mul (by norm_num) (by positivity)]
  ring

theorem bias_difference (hm : 0<m) (hn : m≤n) :
    bias n≤bias m ∧ bias m-bias n≤remainder m-remainder n := by
  induction n,hn using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hx := midpoint (Nat.cast_pos.mpr (hm.trans_le hk))
    have he : bias k-bias (k+1)=(log (k+1:ℝ)-log k-2/(2*k+1:ℝ)) := by
      rw [bias,bias,mid_step,Nat.cast_succ];ring
    have ht : bias k-bias (k+1) ≤ remainder k-remainder (k+1) := by
      rw [he,remainder,remainder,Nat.cast_add,Nat.cast_one]
      exact hx.2
    exact ⟨by linarith [hx.1,ih.1],by linarith [ih.2]⟩

/-- Effective second-order control of 2 H_(2M) - H_M after removing
its leading logarithm and constant. -/
theorem bias_bounds (hm : 0<m) : 0≤bias m ∧ bias m≤1/(8*(m:ℝ)^2) := by
  refine ⟨le_of_tendsto bias_limit ((eventually_ge_atTop m).mono
    fun n h => (bias_difference hm h).1),?_⟩
  have h := bias_limit.const_sub (bias m)
  rw [sub_zero] at h
  apply le_of_tendsto h
  filter_upwards [eventually_ge_atTop m] with n hn
  exact (bias_difference hm hn).2.trans (sub_le_self _ (by unfold remainder;positivity))

theorem mid_eq (M : ℕ) : mid M=∑ i ∈ range M,2/(2*i+1:ℝ) := by
  induction M with
  | zero => simp [mid]
  | succ k ih => rw [mid_step,ih,sum_range_succ]

end
end RoughParity
end
