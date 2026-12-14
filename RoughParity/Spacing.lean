module

public import RoughParity.Determinants
public import RoughParity.Packing

/-! # A gap within each determinant class, also at a vanishing root -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace RoughParity
@[expose] public section


variable {s t x y z w c e : ℤ}

/-- In a congruence class for the norm, consecutive smaller coordinates
grow by a factor at least 3/2. The zero coordinate is permitted. -/
theorem integer_gap (he : 0<e) (hc : 0<c) (hc' : c≤s) (hst : t<s)
    (hx : 0≤x) (hxy : x≤y) (hzw : z≤w) (hz : x<z)
    (h₁ : s*y^2+t*e=t*x^2+s*e) (h₂ : s*w^2+t*e=t*z^2+s*e)
    (hd : (s-t)*e ∣ 2*c*(x*w-z*y)) :
    3*x≤2*z := by
  have hs := hc.trans_le hc'
  have hgap := sub_pos.mpr hst
  have hxz : 0 < x+z := by linarith
  obtain ⟨k,hk⟩ := hd
  have heq : s*k*(x*w+z*y)=2*c*(x-z)*(x+z) := by
    apply mul_left_cancel₀ (by positivity : (s-t)*e≠0)
    linear_combination 2*c*determinant h₁ h₂ - s*(x*w+z*y)*hk
  have hk' : k≠0 := by
    intro h
    rw [h,mul_zero,zero_mul] at heq
    exact mul_ne_zero (mul_ne_zero (by positivity) (sub_ne_zero.mpr hz.ne)) hxz.ne' heq.symm
  have hk₁ : 1≤|k| := by rw [le_abs];omega
  have hsum : x*(x+z)≤x*w+z*y := by
    have hz' := hx.trans hz.le
    nlinarith [mul_le_mul_of_nonneg_left (hz.le.trans hzw) hx,
      mul_le_mul_of_nonneg_left hxy hz']
  have hsum' := le_trans (by positivity : 0≤x*(x+z)) hsum
  have hu := congrArg abs heq
  simp only [abs_mul,abs_of_pos hs,abs_of_nonneg hsum',abs_of_pos hc,abs_of_pos hxz,
    abs_of_neg (sub_neg.mpr hz),neg_sub,abs_of_pos (show (0:ℤ)<2 by decide)] at hu
  suffices h : x≤2*(z-x) by omega
  apply le_of_mul_le_mul_left _ (show 0<c*(x+z) by positivity)
  calc
    _ = c*1*(x*(x+z)) := by ring
    _ ≤ s*|k| *(x*w+z*y) := mul_le_mul (mul_le_mul hc' hk₁ zero_le_one hs.le)
      hsum (by positivity) (by positivity)
    _ = _ := hu
    _ = _ := by ring

end
end RoughParity
end
