module

public import RoughParity.BasisData
public import RoughParity.FourScores

/-! # Quantitative model coefficients with a common error -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace RoughParity
public section


/-- The four block coefficients of Theorem 3.2 differ from their
asymptotes by at most 1/(4 M²), all in the same direction. This is an
estimate for the model independently of its transfer to integer cells. -/
theorem decision_coefficients {M : ℕ} (hm : 0<M) :
    accurate M (2*mid M-mid (2*M)) (-log 2) ∧
    accurate M (coefficient M monoGain) (correction monoGain) ∧
    accurate M (mid M) 0 ∧
    accurate M (coefficient M signGain) (correction signGain) := by
  have ht := (correction_rate hm (fun k => (sign_gain_bound k).2) sign_sum).2
  have hs := (correction_rate hm (fun k => (mono_bounds k).2.1) mono_sum).2
  refine ⟨?_,hs,?_,ht⟩
  · have hu := (bias_difference hm (by omega : M≤2*M)).1
    have h₁ := bias_bounds hm
    have h₂ := bias_bounds (by omega : 0<2*M)
    unfold bias at hu h₁ h₂
    rw [Nat.cast_mul,Nat.cast_ofNat,log_mul (by norm_num) (by positivity)] at hu h₂
    rw [accurate,show 1/(4*(M:ℝ)^2)=2*(1/(8*(M:ℝ)^2)) by ring]
    constructor <;> linarith
  have h := bias_bounds hm
  unfold bias at h
  rw [accurate,show 1/(4*(M:ℝ)^2)=2*(1/(8*(M:ℝ)^2)) by ring]
  constructor <;> linarith

/-- The two integer coefficients displayed for the cofactor alone. -/
theorem integer_constants : mid 1=2 ∧ 2*mid 1-mid 2=4/3 := by
  norm_num [mid_eq,Finset.sum_range_succ]

end
end RoughParity
end
