module

public import RoughParity.BasisData
public import RoughParity.Square

/-! # Second-order error for the half-integer harmonic sum -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace RoughParity
public section


variable {x : ℝ}

/-- Elementary midpoint remainder for the logarithm. -/
theorem midpoint (hx : 0<x) :
    0≤log (x+1)-log x-2/(2*x+1) ∧
    log (x+1)-log x-2/(2*x+1) ≤ 1/(8*x^2)-1/(8*(x+1)^2) := by
  let y := 1/(2*x+1)
  have hy : 0≤y := by unfold y;positivity
  have hh : y<1 := by unfold y;rw [div_lt_iff₀ (by positivity : 0<2*x+1)];linarith
  have hl := Real.sum_range_le_log_div hy hh 1
  have hu := Real.log_div_le_sum_range_add hy hh 1
  have he : (1+y)/(1-y)=(x+1)/x := by
    rw [div_eq_div_iff (by linarith : 1-y≠0) hx.ne']
    unfold y
    field_simp;ring
  rw [he,log_div (by positivity) hx.ne'] at hl hu
  norm_num at hl hu
  have h₁ : 2/(2*x+1)=2*y := by unfold y;ring
  rw [h₁]
  refine ⟨by linarith,?_⟩
  apply le_trans (by linarith : log (x+1)-log x-2*y ≤ 2*(y^3/(1-y^2)))
  have he' : 2*(y^3/(1-y^2))=1/(2*(2*x+1)*x*(x+1)) := by
    rw [←mul_div_assoc,div_eq_div_iff (by nlinarith : 1-y^2≠0) (by positivity)]
    unfold y
    field_simp;ring
  rw [he']
  field_simp
  nlinarith

theorem mid_step (n : ℕ) : mid (n+1)=mid n+2/(2*n+1:ℝ) := by
  rw [mid,mid,mul_add,mul_one,show 2*n+2=2*n+1+1 by omega,harmonic_succ (2*n+1),
    harmonic_succ (2*n),harmonic_succ n]
  push_cast
  rw [show 2*(n:ℝ)+1+1=2*(n+1:ℝ) by ring]
  field_simp
  ring

end
end RoughParity
end
