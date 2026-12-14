module

public import RoughParity.BasisData
public import RoughParity.AnalysisBound

/-! # The geometric sum at two frequencies on a half interval -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace RoughParity
public section


open scoped ComplexConjugate
variable {x y : ℝ} {N : ℕ}

theorem wave_norm (x : ℝ) : ‖wave x‖=1 :=
  Complex.norm_exp_I_mul_ofReal _

theorem wave_gap (x y : ℝ) : wave x*conj (wave y)=wave (x-y) := by
  unfold wave
  rw [←Complex.exp_conj,←Complex.exp_add,map_mul,Complex.conj_I,Complex.conj_ofReal]
  push_cast
  congr 1
  ring

theorem chord (hx : 0≤x) (hu : x≤1/2) : 4*x≤‖wave x-1‖ := by
  rw [wave,Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs]
  have hpi := pi_pos
  apply le_trans _ (le_abs_self _)
  have hh := Real.mul_le_sin (by positivity : 0≤2*π*x/2)
    (by nlinarith : 2*π*x/2≤π/2)
  have ht : 2/π*(2*π*x/2)=2*x := by field_simp
  linarith

theorem entry_repr (N : ℕ) (x y : ℝ) :
    entry (range N) character x y = ‖∑ n ∈ range N,wave (x-y)^n‖ := by
  simp only [entry,character,map_pow,←mul_pow,wave_gap]

theorem geometric_bound (N : ℕ) (h : y<x) (hu : x-y≤1/2) :
    entry (range N) character x y*(2*(x-y)) ≤ 1 := by
  let r := wave (x-y)
  have he := norm_sub_le (r^N) 1
  rw [norm_pow,show ‖r‖=1 from wave_norm _,one_pow,norm_one,
    ← geom_sum_mul r N,norm_mul] at he
  rw [entry_repr]
  have hm := mul_le_mul_of_nonneg_left (chord (sub_nonneg.mpr h.le) hu)
    (norm_nonneg (∑ n ∈ range N,r^n))
  unfold r at *
  linarith

theorem diagonal_entry (N : ℕ) (x : ℝ) : entry (range N) character x x=N := by
  rw [entry_repr,sub_self]
  simp [wave]

end
end RoughParity
end
