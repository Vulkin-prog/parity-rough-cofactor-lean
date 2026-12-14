module

public import RoughParity.BasisData
public import RoughParity.Spacing

/-! # Norm classes for a moving centre of reflection -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace RoughParity
public section


variable {s t x y z w c d N : ℕ}

theorem level_lt (hx : x<z) (h : 3*x≤2*z) : level x < level z := by
  have hz : z≠0 := by omega
  by_cases hx' : x=0
  · rw [hx',level,level,Nat.log_mul_base (by decide) (pow_ne_zero _ hz)]
    simp
  have hh : x^2*2*2 ≤ z^2*2 := by nlinarith [Nat.pow_le_pow_left h 2]
  have hm := Nat.log_mono_right (b:=2) hh
  rw [Nat.log_mul_base (by decide) (by positivity)] at hm
  exact hm

theorem compare_roots (ht : t<s) (hx : x≤N) (h₁ : rel (N^2) s t x y) : x≤y := by
  have he : t*N^2+s*x^2≤t*x^2+s*N^2 := by
    zify at ht hx ⊢
    nlinarith [mul_nonneg (sub_nonneg.mpr ht.le)
      (sub_nonneg.mpr (pow_le_pow_left₀ (by positivity) hx 2))]

  change s*y^2+t*N^2=t*x^2+s*N^2 at h₁
  have h : s*x^2≤s*y^2 := by omega
  have := Nat.le_of_mul_le_mul_left h (by omega : 0<s)
  nlinarith

theorem divisibility (hst : t<s) (hc : c^2*d=s*t) (h : rel (N^2) s t x y) :
    (normK N s t:ℤ) ∣ ((t:ℤ)*x)^2-d*((c:ℤ)*y)^2 := by
  refine ⟨-1,?_⟩
  unfold normK
  unfold rel at h
  zify at h hc
  push_cast [Nat.cast_sub hst.le]
  linear_combination -(t:ℤ)*h - (y:ℤ)^2*hc

theorem norm_spacing (hst : t<s) (ht : 0<t) (hn : 0<N) (hc : 0<c) (hcs : c≤s)
    (hx : x≤N) (hz : z≤N) (h₁ : rel (N^2) s t x y) (h₂ : rel (N^2) s t z w)
    (hd : (normK N s t:ℤ) ∣ 2*(t*(x:ℤ)*(c*(w:ℤ))-t*(z:ℤ)*(c*(y:ℤ))))
    (hl : x<z) : level x < level z := by
  have hv := compare_roots hst hx h₁
  have hu := compare_roots hst hz h₂
  have he : ((s:ℤ)-t)*N^2 ∣ 2*c*((x:ℤ)*w-z*y) := by
    apply (mul_dvd_mul_iff_left (by positivity : (t:ℤ)≠0)).mp
    unfold normK at hd
    push_cast [Nat.cast_sub hst.le] at hd
    convert hd using 1 <;> ring
  apply level_lt hl
  unfold rel at h₁ h₂
  zify at h₁ h₂
  exact_mod_cast integer_gap (by positivity) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) h₁ h₂ he

end
end RoughParity
end
