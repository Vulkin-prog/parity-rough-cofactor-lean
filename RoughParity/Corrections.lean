module

public import RoughParity.BasisData
public import RoughParity.Bias

/-! # One second-order estimate for the decision corrections -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace RoughParity
public section


variable {M : ℕ} {d : ℕ → ℝ}

theorem gap_eq (hm : 0<M) (k : ℕ) : gap M k=logBlock k-block M k := by
  rw [gap,bias,bias,block,logBlock,log_div (by positivity) (by positivity),
    Nat.cast_mul,Nat.cast_mul,log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity)]
  push_cast
  ring

theorem gap_nonneg (hm : 0<M) (k : ℕ) : 0≤gap M k :=
  sub_nonneg.mpr (bias_difference (by positivity : 0<(k+1)*M)
    (Nat.mul_le_mul_right M (by omega : k+1≤k+2))).1

theorem gap_price (hm : 0<M) : Summable (gap M) ∧ ∑' k,gap M k ≤ bias M := by
  have he (n : ℕ) : ∑ k ∈ range n,gap M k ≤ bias M := by
    have ht := sum_range_sub' (fun k => bias ((k+1)*M)) n
    change (∑ k ∈ range n,gap M k) = bias ((0+1)*M)-bias ((n+1)*M) at ht
    rw [ht,zero_add,one_mul]
    exact sub_le_self _ (bias_bounds (by positivity)).1
  have hs := summable_of_sum_range_le (gap_nonneg hm) he
  exact ⟨hs,hs.tsum_le_of_sum_range_le he⟩

/-- Common sign and rate of the error in the block expansion. The
estimate is uniform over every summable score increment sequence
bounded by one, including increments of either sign. -/
theorem correction_rate (hm : 0<M) (hd : ∀ k,|d k|≤1)
    (hs : Summable (fun k => d k*logBlock k)) :
    Summable (fun k => d k*block M k) ∧
    0 ≤ coefficient M d-(log M+coeff+correction d) ∧
    coefficient M d-(log M+coeff+correction d) ≤ 1/(4*(M:ℝ)^2) := by
  obtain ⟨hg,ht⟩ := gap_price hm
  have hu (k : ℕ) : ‖d k*gap M k‖ ≤ gap M k := by
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (gap_nonneg hm k)]
    exact mul_le_of_le_one_left (gap_nonneg hm k) (hd k)
  have hv : Summable (fun k => d k*gap M k) := hg.of_norm_bounded hu
  have hw := (norm_tsum_le_tsum_norm hv.norm).trans ((hv.norm.tsum_le_tsum hu hg).trans ht)
  rw [Real.norm_eq_abs,abs_le] at hw
  have he : (fun k => d k*block M k) = (fun k => d k*logBlock k-d k*gap M k) := by
    funext k;rw [gap_eq hm];ring
  refine ⟨he.symm ▸ hs.sub hv,?_⟩
  unfold coefficient correction
  rw [he,hs.tsum_sub hv]
  have hl := (bias_bounds hm).2
  unfold bias at hw hl
  rw [show 1/(4*(M:ℝ)^2)=2*(1/(8*(M:ℝ)^2)) by ring]
  constructor <;> linarith [hw.1,hw.2]

end
end RoughParity
end
