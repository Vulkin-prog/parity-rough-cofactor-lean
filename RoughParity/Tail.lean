module

public import RoughParity.BasisData
public import RoughParity.Cutoff
public import RoughParity.Collisions

/-! # Passing from a uniform moment to an exceptional set -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace RoughParity
public section


variable {C H A B : ℝ} {X K : ℕ} {f : ℕ → ℕ} {F G E : Finset ℕ}

theorem budget_mono (h : F ⊆ G) (hg : budget X H A G) : budget X H A F :=
  (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card h))
    (Real.rpow_nonneg (log_natCast_nonneg X) H)).trans hg

theorem budget_union (hf : budget X H A F) (hg : budget X H B G) :
    budget X H (A+B) (F ∪ G) := by
  have he : ((F∪G).card:ℝ) ≤ (F.card:ℝ)+G.card := by exact_mod_cast card_union_le F G
  unfold budget at *
  rw [add_mul]
  convert (mul_le_mul_of_nonneg_right he
    (Real.rpow_nonneg (log_natCast_nonneg X) H)).trans _ using 1
  rw [add_mul]
  exact add_le_add hf hg

/-- Markov's inequality for the complete dyad, without any distribution or
independence hypothesis on the values of the other forms. -/
theorem tail_bound (ha : admissible C H X) (hf : form X K f) :
    budget X H (factorCost C H*K) (tail C X f) := by
  obtain ⟨_,hγ,_,he⟩ := gamma_data ha
  let g := fun n => tilt (gammaX H X) (small (erased C X) n)
  have hs : tail C X f ⊆ rows X := filter_subset _ _
  have hi : (tail C X f).image f ⊆ Icc 1 (K*X) := by
    intro n hn
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hn
    exact mem_Icc.mpr (hf.2 m (hs hm))
  unfold budget
  calc
    _ = ∑ _i ∈ tail C X f,(log X)^H := by simp
    _ ≤ ∑ i ∈ tail C X f,g (f i) := by
      apply sum_le_sum
      intro i h
      rw [Real.rpow_def_of_pos (show 0<log X by linarith [ha.2.2.1]),mul_comm,←he]
      exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (mem_filter.mp h).2.le hγ)
    _ = ∑ i ∈ (tail C X f).image f,g i :=
      (sum_image (hf.1.mono (show (↑(tail C X f) : Set ℕ) ⊆ ↑(rows X) from hs))).symm
    _ ≤ moment (erased C X) (gammaX H X) (K*X) :=
      sum_le_sum_of_subset_of_nonneg hi (fun _ _ _ => (exp_pos _).le)
    _ ≤ factorCost C H*(K*X:ℕ) := admissible_moment ha _
    _ = _ := by rw [Nat.cast_mul,mul_assoc]

end
end RoughParity
end
