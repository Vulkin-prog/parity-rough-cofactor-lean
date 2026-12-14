module

public import RoughParity.BasisData

/-! # Fixed-ratio collisions in one square-root interval -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace RoughParity
public section


variable {x y z w s t e R A B : ℤ}

/-- Difference of two square relations for the same ordered ratio.
The fixed additive shift appears exactly once. -/
theorem determinant (h₁ : s*y^2+t*e=t*x^2+s*e) (h₂ : s*w^2+t*e=t*z^2+s*e) :
    s*(x*w-z*y)*(x*w+z*y)=e*(s-t)*(x-z)*(x+z) := by
  linear_combination x^2*h₂-z^2*h₁

/-- If the determinant vanishes the positive roots agree. -/
theorem not_parallel (hx : 0<x) (hz : 0<z) (he : 0<e) (hn : s≠t)
    (h₁ : s*y^2+t*e=t*x^2+s*e) (h₂ : s*w^2+t*e=t*z^2+s*e)
    (hd : x*w-z*y=0) : x=z := by
  have ht := (determinant h₁ h₂).symm
  rw [hd,mul_zero,zero_mul] at ht
  have hh := (mul_eq_zero.mp ht).resolve_right (by positivity : x+z≠0)
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (mul_ne_zero he.ne' (sub_ne_zero.mpr hn)))

/-- Separation by an absolute fraction of the root scale. No squarefree
decomposition or unit group is needed, even for a square ratio. -/
theorem separated (hr : 0<R) (he : 0<e)
    (ht : 0<t) (hn : t<s) (hx : R≤x) (hy : R≤y) (hz : R≤z) (hw : R≤w)
    (h₁ : s*y^2+t*e=t*x^2+s*e) (h₂ : s*w^2+t*e=t*z^2+s*e) (h : x≠z) :
    R < e*|x-z| := by
  have hp := hr.trans_le hx
  have hq := hr.trans_le hz
  have hs := ht.trans hn
  have hd : x*w-z*y≠0 := fun g => h (not_parallel hp hq he hn.ne' h₁ h₂ g)
  have hd' : 1≤|x*w-z*y| := by rw [le_abs];omega
  have hw' : R*(x+z)≤x*w+z*y := by
    nlinarith [mul_le_mul_of_nonneg_left hw hp.le,mul_le_mul_of_nonneg_left hy hq.le]
  have hd₀ := congrArg abs (determinant h₁ h₂)
  simp only [abs_mul,abs_of_pos hs,abs_of_pos he,abs_of_pos (add_pos hp hq),
    abs_of_pos (show 0<x*w+z*y from lt_of_lt_of_le (by positivity) hw')] at hd₀
  have hh : |s-t| < s := abs_lt.mpr (by omega)
  have hz' := abs_pos.mpr (sub_ne_zero.mpr h)
  apply lt_of_mul_lt_mul_left _ (by positivity : 0≤s*(x+z))
  calc
    _ = s*1*(R*(x+z)) := by ring
    _ ≤ s*|x*w-z*y| * (x*w+z*y) := mul_le_mul (mul_le_mul_of_nonneg_left hd' hs.le)
      hw' (by positivity) (by positivity)
    _ = _ := hd₀
    _ < e*s*|x-z| * (x+z) := by gcongr
    _ = _ := by ring


end
end RoughParity
end
