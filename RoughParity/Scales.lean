module

public import RoughParity.BasisData
public import RoughParity.Farey

/-! # Summing rational energies with an inverse denominator weight -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace RoughParity
public section


variable {h Q N : ℕ} {J : Finset ℚ}

theorem scale_mono {d : ℕ} (hh : 0<h) (hd : h≤d) (hq : d≤Q) :
    2/(d:ℝ)*(2*(N+d^2*(1+log ((d:ℝ)^2)))) ≤ scaleCost h Q N := by
  have hd' : (0:ℝ)<d := Nat.cast_pos.mpr (hh.trans_le hd)
  have hq' : (d:ℝ)≤Q := by exact_mod_cast hq
  have hp : (1:ℝ)≤d := by exact_mod_cast (hh.trans_le hd)
  have hl := log_le_log (by positivity : 0<(d:ℝ)^2) (pow_le_pow_left₀ hd'.le hq' 2)
  calc
    _ = 4*((N:ℝ)/d+d*(1+log ((d:ℝ)^2))) := by field_simp;ring
    _ ≤ _ := by
      have hh' : 0≤log ((d:ℝ)^2) := log_nonneg (one_le_pow₀ hp)
      unfold scaleCost
      gcongr

theorem one_scale (hh : 0<h) (hb : ∀ x ∈ J,0≤x ∧ x≤1 ∧ h≤x.den ∧ x.den≤Q)
    (k : ℕ) (hk : ∀ x ∈ J,Nat.log 2 x.den=k) (N : ℕ) (a : ℕ → ℂ) :
    ∑ x ∈ J,energy N a x / x.den ≤ scaleCost h Q N * ∑ n ∈ range N,‖a n‖^2 := by
  rcases J.eq_empty_or_nonempty with hj|hj
  · rw [hj,sum_empty]
    have hl := log_natCast_nonneg Q
    unfold scaleCost
    rw [log_pow]
    positivity
  obtain ⟨u,hu,hm⟩ := J.exists_max_image Rat.den hj
  have ht := rational_sieve (D:=u.den) J
    (fun x hx => ⟨(hb x hx).1,(hb x hx).2.1,hm x hx⟩) N a
  calc
    _ ≤ (2/u.den:ℝ)*∑ x ∈ J,energy N a x := by
      rw [mul_sum]
      apply sum_le_sum
      intro x hx
      have hm' : u.den≤2*x.den := by
        apply (Nat.lt_pow_succ_log_self (by decide : 1<2) u.den).le.trans
        rw [hk _ hu,←hk _ hx,pow_succ']
        exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ x.den_ne_zero)
      have h₁ := Nat.cast_pos (α:=ℝ) |>.mpr u.den_pos
      have h₂ := Nat.cast_pos (α:=ℝ) |>.mpr x.den_pos
      rw [div_eq_mul_one_div,mul_comm _ (energy _ _ _)]
      apply mul_le_mul_of_nonneg_left _ (energy_nn _ _ _)
      rw [div_le_div_iff₀ h₂ h₁,one_mul]
      exact_mod_cast hm'
    _ ≤ _ := by
      apply (mul_le_mul_of_nonneg_left ht (by positivity : (0:ℝ)≤2/u.den)).trans
      rw [←mul_assoc]
      exact mul_le_mul_of_nonneg_right (scale_mono hh (hb _ hu).2.2.1 (hb _ hu).2.2.2)
        (sum_nonneg fun _ _ => sq_nonneg _)

/-- Weighted large sieve, with the minimum allowed denominator tracked. -/
theorem weighted_sieve (hh : 0<h) (hb : ∀ x ∈ J,0≤x ∧ x≤1 ∧ h≤x.den ∧ x.den≤Q)
    (N : ℕ) (a : ℕ → ℂ) :
    ∑ x ∈ J,energy N a x / x.den ≤
      (Nat.log 2 Q+1:ℝ)*(scaleCost h Q N * ∑ n ∈ range N,‖a n‖^2) := by
  have hm (x) (hx : x∈J) : Nat.log 2 x.den ∈ range (Nat.log 2 Q+1) :=
    mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (hb _ hx).2.2.2))
  rw [←sum_fiberwise_of_maps_to hm]
  have he (k : ℕ) (_ : k∈range (Nat.log 2 Q+1)) :=
    one_scale (J:={x ∈ J | Nat.log 2 x.den=k}) hh (h:=h) (Q:=Q)
      (fun x hx => hb x (mem_filter.mp hx).1) k (fun x hx => (mem_filter.mp hx).2) N a
  simpa using sum_le_sum he

end
end RoughParity
end
