module

public import RoughParity.BasisData
public import RoughParity.Kernel

/-! # Frequency packing on two sides of a point -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace RoughParity
public section


variable {H : ℕ} {J : Finset ℝ} {x y z : ℝ}

theorem slot_injective (hs : halfSpaced J H) (x : ℝ) : Set.InjOn (slot H x) ↑J := by
  intro y hy z hz he
  by_contra hn
  have hd := (hs _ hy _ hz hn).1
  unfold slot at he
  obtain ⟨he,hf⟩ := Prod.mk.inj he
  simp only [decide_eq_decide] at hf
  have h₁ := Nat.floor_le (show 0≤(H:ℝ)*|x-y| by positivity)
  have h₂ := Nat.floor_le (show 0≤(H:ℝ)*|x-z| by positivity)
  have h₃ := Nat.lt_floor_add_one ((H:ℝ)*|x-y|)
  have h₄ := Nat.lt_floor_add_one ((H:ℝ)*|x-z|)
  rw [he] at h₁ h₃
  have h₅ : |(H:ℝ)*(|x-y|-|x-z|)|<1 := by
    rw [abs_lt]
    constructor <;> linarith
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)] at h₅
  have h : |(|x-y|-|x-z|)|=|y-z| := by
    by_cases hl : x≤y
    · rw [abs_of_nonpos (sub_nonpos.mpr hl),abs_of_nonpos (sub_nonpos.mpr (hf.mp hl)),
        show -(x-y) - -(x-z)=y-z by ring]
    rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge hl)),
      abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge (mt hf.mpr hl))),
      sub_sub_sub_cancel_left,abs_sub_comm]
  rw [h] at h₅
  exact h₅.not_ge hd

theorem slot_range (hs : halfSpaced J H) (hx : x∈J) (hy : y∈J.erase x) :
    slot H x y ∈ Icc 1 H ×ˢ (univ : Finset Bool) := by
  obtain ⟨hne,hy⟩ := mem_erase.mp hy
  obtain ⟨hl,hu⟩ := hs x hx y hy hne.symm
  exact mem_product.mpr ⟨mem_Icc.mpr ⟨Nat.le_floor (by simpa using hl),Nat.floor_le_of_le
    (mul_le_of_le_one_right (Nat.cast_nonneg _) (by linarith))⟩,mem_univ _⟩

theorem slot_bound (hs : halfSpaced J H) (hx : x∈J) (hy : y∈J.erase x) (N : ℕ) :
    entry (range N) character x y ≤ H/2*(↑(slot H x y).1:ℝ)⁻¹ := by
  have ht : 1≤(slot H x y).1 := (mem_Icc.mp (mem_product.mp (slot_range hs hx hy)).1).1
  obtain ⟨hne,hy⟩ := mem_erase.mp hy
  have hu := (hs _ hx _ hy hne.symm).2
  have he : entry (range N) character x y*(2*|x-y|) ≤ 1 := by
    rcases lt_or_gt_of_ne hne with h|h
    · rw [abs_of_pos (sub_pos.mpr h)] at hu ⊢
      exact geometric_bound _ h hu
    rw [abs_sub_comm,abs_of_pos (sub_pos.mpr h)] at hu ⊢
    rw [entry_symm]
    exact geometric_bound _ h hu
  rw [←div_eq_mul_inv,le_div_iff₀ (by exact_mod_cast ht : (0:ℝ)<(slot H x y).1)]
  apply (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity : 0≤(H:ℝ)*|x-y|))
    (show 0≤entry (range N) character x y from norm_nonneg _)).trans
  linarith [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg H)]

end
end RoughParity
end
