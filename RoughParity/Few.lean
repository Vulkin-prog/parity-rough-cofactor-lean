module

public import RoughParity.BasisData
public import RoughParity.UniformMirror
public import RoughParity.Decoder

/-! # Counting observations with only a few preimages -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace RoughParity
public section


variable {X : ℕ} {B W : ℝ} {F : Finset ℕ} {f : ℕ → ℕ × ℕ}

theorem pair_alphabet (hx : B≤X) (hf : ∀ n ∈ F,shortPair B (f n)) :
    (F.image f).card ≤ ⌊B⌋₊*maxTau X := by
  have hp (p) (h : p∈F.image f) : shortPair B p := by
    obtain ⟨n,hn,rfl⟩ := mem_image.mp h
    exact hf _ hn
  apply count_fibres (T:=Icc 1 ⌊B⌋₊) (fun p => p.1*p.2)
  · intro p h
    obtain ⟨a,b,c⟩ := hp _ h
    exact mem_Icc.mpr ⟨Nat.mul_pos a b,Nat.le_floor (by exact_mod_cast c)⟩
  · simp [Nat.card_Icc]
  intro k hk V hv
  obtain ⟨hl,hu⟩ := mem_Icc.mp hk
  have hx' : ⌊B⌋₊ ≤ X := Nat.floor_le_of_le hx
  have hkk : k ≤ X^6 := by
    have := hu.trans hx'
    exact this.trans (Nat.le_self_pow (by decide : 6≠0) X)
  apply count_image (T:=k.divisors) Prod.fst
  · intro p h
    exact Nat.mem_divisors.mpr ⟨⟨p.2,(hv p h).2.symm⟩,by omega⟩
  · intro p ha q hb h
    have hh : p.1*p.2=q.1*q.2 := (hv _ ha).2.trans (hv _ hb).2.symm
    rw [←h] at hh
    exact Prod.ext h (Nat.eq_of_mul_eq_mul_left (hp _ (hv _ ha).1).1 hh)
  · exact le_sup (f:=fun n : ℕ => n.divisors.card) (mem_range.mpr (Nat.lt_succ_of_le hkk))

theorem few_bound (hb : 0≤B) (hx : B≤X) (hw : 0≤W) (hf : ∀ n ∈ F,shortPair B (f n)) :
    ((few F f W).card:ℝ) ≤ B*(maxTau X:ℝ)*W := by
  have hq : few F f W ⊆ F := filter_subset _ _
  rw [card_eq_sum_card_fiberwise (s:=few F f W) (t:=F.image f) (f:=f)
    (fun n h => mem_image_of_mem _ (hq h)),Nat.cast_sum]
  calc
    _ ≤ ∑ _i ∈ F.image f, W := by
      apply sum_le_sum
      intro b _
      by_cases h : ((few F f W).filter (fun n => f n=b)).Nonempty
      · obtain ⟨n,h⟩ := h
        obtain ⟨hs,rfl⟩ := mem_filter.mp h
        exact (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hq))).trans
          (mem_filter.mp hs).2.le
      rw [not_nonempty_iff_eq_empty.mp h,card_empty,Nat.cast_zero]
      exact hw
    _ = ((F.image f).card:ℝ)*W := by simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ hw
      apply (Nat.cast_le.mpr (pair_alphabet hx hf) : (_:ℝ)≤_).trans
      rw [Nat.cast_mul]
      exact mul_le_mul_of_nonneg_right (Nat.floor_le hb) (Nat.cast_nonneg _)

end
end RoughParity
end
