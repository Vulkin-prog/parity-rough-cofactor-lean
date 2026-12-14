module

public import RoughParity.BasisData
public import RoughParity.Parts

/-! # Exact recurrence for a tilted moment -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace RoughParity
public section


variable {P : Finset ℕ} {N p m n : ℕ} {γ : ℝ}

theorem tilt_mul (γ : ℝ) (hn : 0<n) (hm : 0<m) :
    tilt γ (n*m)=tilt γ n * tilt γ m := by
  rw [tilt,Nat.cast_mul,log_mul (by positivity) (by positivity),mul_add,exp_add];rfl

theorem sum_multiples (hp : 0<p) (N : ℕ) (f : ℕ → ℝ) (hf : ∀ n,¬p∣n → f n=0) :
    ∑ n ∈ Icc 1 N,f n = ∑ m ∈ Icc 1 (N/p),f (p*m) := by
  rw [← sum_filter_of_ne (p:=fun n => p∣n) (fun n _ hn => by
    by_contra h;exact hn (hf n h))]
  symm
  apply sum_bij (fun m _ => p*m)
  · intro m hm
    obtain ⟨hm₁,hm₂⟩ := mem_Icc.mp hm
    rw [Nat.le_div_iff_mul_le hp,mul_comm] at hm₂
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hp hm₁,hm₂⟩,dvd_mul_right _ _⟩
  · exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hp h
  · intro n hn
    obtain ⟨hn,⟨m,rfl⟩⟩ := mem_filter.mp hn
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hn
    exact ⟨m,mem_Icc.mpr ⟨Nat.pos_of_mul_pos_left h₁,
      (Nat.le_div_iff_mul_le hp).mpr (by rwa [mul_comm])⟩,rfl⟩
  · exact fun _ _ => rfl

/-- Adding one prime leaves only multiples of this prime in the difference.
The two shorter sums have exactly the same endpoint. -/
theorem moment_rec (hp : p.Prime) (ha : p∉P) (γ : ℝ) (N : ℕ) :
    moment (insert p P) γ N - moment P γ N =
    tilt γ p*moment (insert p P) γ (N/p) - moment P γ (N/p) := by
  unfold moment
  rw [←sum_sub_distrib,mul_sum,←sum_sub_distrib,
    sum_multiples hp.pos N _ (fun n hn => by rw [small_off ha hn,sub_self])]
  apply sum_congr rfl
  intro m hm
  have hm' : 0<m := (mem_Icc.mp hm).1
  obtain ⟨h₁,h₂⟩ := small_prime hp ha
  rw [small_mul _ hp.pos hm',small_mul _ hp.pos hm',h₁,h₂,one_mul,
    tilt_mul _ hp.pos (small_pos _ _)]

end
end RoughParity
end
