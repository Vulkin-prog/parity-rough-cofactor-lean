module

public import RoughParity.Denominators

/-! # Exact orthogonality for any positive modulus -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace RoughParity
@[expose] public section


open scoped ComplexConjugate
variable {q : ℕ} {x : ℝ}

theorem wave_one : wave x=1 ↔ ∃ k : ℤ,x=k := by
  rw [wave,Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨k,h⟩
    refine ⟨k,Complex.ofReal_injective ?_⟩
    apply mul_left_cancel₀ (by
      have := pi_pos
      exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast pi_ne_zero))
        Complex.I_ne_zero : (2*(π:ℂ))*Complex.I≠0)
    push_cast at *
    linear_combination h
  rintro ⟨k,rfl⟩
  refine ⟨k,?_⟩
  push_cast
  ring

theorem wave_power (t : ℝ) (n : ℕ) : wave t ^ n=wave (n*t) := by
  rw [wave,wave,←Complex.exp_natCast_mul]
  push_cast
  congr 1
  ring

theorem char_pair (n m r q : ℕ) :
    character ((r:ℝ)/q) n*conj (character ((r:ℝ)/q) m) =
      wave (((n:ℝ)-m)/q)^r := by
  rw [character,character,wave_power,wave_power,wave_gap,wave_power]
  congr 1
  ring

theorem char_ortho (hq : 0<q) (n m : ℕ) :
    ∑ r ∈ range q,character ((r:ℝ)/q) n*conj (character ((r:ℝ)/q) m) =
      if n%q=m%q then (q:ℂ) else 0 := by
  have hq' : (0:ℝ)<q := by exact_mod_cast hq
  have he : wave (((n:ℝ)-m)/q)=1 ↔ n%q=m%q := by
    rw [wave_one,eq_comm (a:=n%q)]
    change _ ↔ m≡n [MOD q]
    rw [Nat.modEq_iff_dvd]
    constructor
    · rintro ⟨k,h⟩
      rw [div_eq_iff hq'.ne',mul_comm] at h
      exact ⟨k,by exact_mod_cast h⟩
    rintro ⟨k,h⟩
    refine ⟨k,?_⟩
    rw [div_eq_iff hq'.ne',mul_comm]
    exact_mod_cast h
  simp_rw [char_pair]
  split
  next h => simp [he.mpr h]
  next h =>
    have hv : wave (((n:ℝ)-m)/q)^q=1 := by
      rw [wave_power,wave_one]
      exact ⟨(n:ℤ)-m,by push_cast;field_simp⟩
    have hd := geom_sum_mul (wave (((n:ℝ)-m)/q)) q
    rw [hv,sub_self] at hd
    exact (mul_eq_zero.mp hd).resolve_right (sub_ne_zero.mpr (mt he.mp h))

end
end RoughParity
end
