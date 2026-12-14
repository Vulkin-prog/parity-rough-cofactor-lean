module

public import RoughParity.Frequencies

/-! # An elementary additive large sieve with an explicit logarithm -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace RoughParity
@[expose] public section


variable {H : ℕ} {J : Finset ℝ}

theorem slot_sum (H : ℕ) :
    ∑ p ∈ Icc 1 H ×ˢ (univ : Finset Bool),(H:ℝ)/2*(p.1:ℝ)⁻¹ ≤ H*(1+log H) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (harmonic_le_one_add_log H) (Nat.cast_nonneg H))
  rw [sum_product,harmonic_eq_sum_Icc,Rat.cast_sum,mul_sum]
  apply sum_le_sum
  intro p _
  simp
  linarith

theorem sieve_row (hs : halfSpaced J H) (N : ℕ) (x : ℝ) (hx : x∈J) :
    ∑ y ∈ J,entry (range N) character x y ≤ (N:ℝ)+H*(1+log H) := by
  rw [←add_sum_erase _ _ hx,diagonal_entry]
  apply add_le_add le_rfl
  apply le_trans _ (slot_sum H)
  apply sum_le_sum_of_injOn (slot H x)
  · exact (slot_injective hs x).mono (by exact erase_subset _ _)
  · intro p hp
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hp
    exact slot_range hs hx hy
  · exact fun _ hy => slot_bound hs hx hy N
  intro p _ _
  positivity

/-- Additive large sieve on a half interval. The frequencies can be an
arbitrary separated subset. The loss is harmless under a strict power margin. -/
theorem half_sieve (hs : halfSpaced J H) (N : ℕ) (a : ℕ → ℂ) :
    (∑ x ∈ J,‖∑ n ∈ range N,a n*character x n‖^2) ≤
      ((N:ℝ)+H*(1+log H)) * ∑ n ∈ range N,‖a n‖^2 := by
  exact dual_bound (by have := log_natCast_nonneg H;positivity) (sieve_row hs N) a

/-- No circular separation across the endpoints is required. Split the
frequencies into two half intervals. -/
theorem large_sieve (hb : ∀ x ∈ J,0≤x ∧ x≤1) (hs : ∀ x ∈ J,∀ y ∈ J,x≠y → 1≤H*|x-y|)
    (N : ℕ) (a : ℕ → ℂ) :
    (∑ x ∈ J,‖∑ n ∈ range N,a n*character x n‖^2) ≤
      2*((N:ℝ)+H*(1+log H)) * ∑ n ∈ range N,‖a n‖^2 := by
  rw [←sum_filter_add_sum_filter_not J (fun x => x≤1/2),mul_assoc,two_mul]
  apply add_le_add
  · apply half_sieve
    intro x hx y hy he
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    obtain ⟨hy,hy'⟩ := mem_filter.mp hy
    exact ⟨hs x hx y hy he,abs_le.mpr (by constructor <;> linarith [(hb x hx).1,(hb y hy).1])⟩
  apply half_sieve
  intro x hx y hy he
  obtain ⟨hx,hx'⟩ := mem_filter.mp hx
  obtain ⟨hy,hy'⟩ := mem_filter.mp hy
  exact ⟨hs x hx y hy he,abs_le.mpr (by constructor <;> linarith [(hb x hx).2,(hb y hy).2])⟩

end
end RoughParity
end
