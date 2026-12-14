module

public import RoughParity.Euler

/-! # Uniform moment estimates up to a moving cutoff -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace RoughParity
@[expose] public section


variable {P : Finset ℕ} {p N : ℕ} {γ v y : ℝ}

theorem exponential_gap {x : ℝ} (h : x≤v) (hx : 0≤x) :
    exp x - 1 ≤ exp v*x := by
  have hh := mul_le_mul_of_nonneg_right (add_one_le_exp (-x)) (exp_pos x).le
  rw [←exp_add,neg_add_cancel,exp_zero] at hh
  exact (show exp x-1 ≤ exp x*x by linarith).trans (mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr h) hx)

theorem local_bound (hp : p.Prime) (hγ : 0≤γ) (hh : γ≤1/2) (hv : γ*log p≤v) :
    1+excess γ p ≤ exp (4*exp v*γ*weight p) := by
  have he : (0:ℝ)<p := Nat.cast_pos.mpr hp.pos
  have hu := (tilt_bounds hp hγ hh).2
  have hm := exponential_gap hv (mul_nonneg hγ (log_natCast_nonneg p))
  have hb : 0≤4*exp v*γ*weight p :=
    mul_nonneg (by positivity) (div_nonneg (log_natCast_nonneg _) he.le)
  apply le_trans _ (add_one_le_exp _)
  rw [add_comm 1]
  apply add_le_add_left
  unfold excess
  rw [div_le_iff₀ (by linarith : 0<(p:ℝ)-tilt γ p)]
  calc
    _ ≤ exp v*(γ*log p) := hm
    _ = 4*exp v*γ*weight p*(p/4) := by unfold weight;field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hb

/-- Exact finite Euler product majorant. -/
theorem euler_moment (hp : ∀ p ∈ P,Nat.Prime p) (hγ : 0≤γ) (hh : γ≤1/2) (N : ℕ) :
    moment P γ N ≤ (∏ p ∈ P,(1+excess γ p))*N := by
  induction P using Finset.induction_on generalizing N with
  | empty => simp [moment,tilt,small,Nat.card_Icc]
  | @insert p P ha ih =>
    simp only [forall_mem_insert] at hp
    rw [prod_insert ha]
    exact moment_step hp.1 ha hγ hh (prod_nonneg fun q hq =>
      add_nonneg zero_le_one (local_identity (hp.2 q hq) hγ hh).1) (ih hp.2) _

theorem euler_bound (hy : 1≤y) (hγ : 0≤γ) (hh : γ≤1/2) (hv : γ*log y≤v) :
    (∏ p ∈ ⌊y⌋₊.primesLE,(1+excess γ p)) ≤ exp (8*exp v*v) := by
  have hp (p) (h : p∈⌊y⌋₊.primesLE) := (Nat.mem_primesLE.mp h).2
  calc
    _ ≤ ∏ p ∈ ⌊y⌋₊.primesLE,exp (4*exp v*γ*weight p) := by
      apply Finset.prod_le_prod₀ (fun p h => add_nonneg zero_le_one (local_identity (hp p h) hγ hh).1)
      intro p h
      have hb := (Nat.mem_primesLE.mp h).1
      apply local_bound (hp p h) hγ hh
      exact (mul_le_mul_of_nonneg_left (log_le_log (Nat.cast_pos.mpr (hp p h).pos)
        ((Nat.le_floor_iff (by linarith)).mp hb)) hγ).trans hv
    _ = exp (4*exp v*γ*(∑ p ∈ ⌊y⌋₊.primesLE,weight p)) := by rw [←Real.exp_sum,←mul_sum]
    _ ≤ exp (4*exp v*γ*(2*log y)) := exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (log_prime_sum hy) (by positivity))
    _ ≤ _ := exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hv (exp_pos v).le])

/-- First estimate in §2.1 at finite length, uniform for every admissible tilt. -/
theorem uniform_moment (hy : 1≤y) (hγ : 0≤γ) (hh : γ≤1/2) (hv : γ*log y≤v) (N : ℕ) :
    moment ⌊y⌋₊.primesLE γ N ≤ exp (8*exp v*v)*N :=
  (euler_moment (P:=⌊y⌋₊.primesLE) (fun _ h => (Nat.mem_primesLE.mp h).2) hγ hh N).trans
    (mul_le_mul_of_nonneg_right (euler_bound hy hγ hh hv) (Nat.cast_nonneg _))

end
end RoughParity
end
