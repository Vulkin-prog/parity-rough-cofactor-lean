module

public import RoughParity.BasisData
public import RoughParity.Tail

/-! # An exact finite optimum over all tests chosen after observing the cells -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace RoughParity
public section


variable {α β : Type} {F : Finset α} {z : α → ℝ} {o : α → β} {g : β → ℝ}

theorem score_cells (F : Finset α) (z : α → ℝ) (o : α → β) (g : β → ℝ) :
    score F z o g = ∑ b ∈ F.image o,signed F z o b*g b := by
  unfold score
  rw [←sum_fiberwise_of_maps_to (g:=o) (t:=F.image o) (fun i hi => mem_image_of_mem o hi)]
  apply sum_congr rfl
  intro b _
  rw [signed,sum_mul]
  exact sum_congr rfl fun a ha => by rw [(mem_filter.mp ha).2]

theorem optimal (hg : ∀ b, |g b|≤1) : |score F z o g|≤best F z o := by
  rw [score_cells,best]
  apply le_trans (abs_sum_le_sum_abs _ _)
  apply sum_le_sum
  intro b _
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hg b)

theorem attained (F : Finset α) (z : α → ℝ) (o : α → β) :
    (∀ b, |decideSign F z o b|≤1) ∧ score F z o (decideSign F z o)=best F z o := by
  refine ⟨fun b => by unfold decideSign;split <;> norm_num,?_⟩
  rw [score_cells,best]
  apply sum_congr rfl
  intro b _
  unfold decideSign
  split
  next h => rw [abs_of_neg h];ring
  next h => rw [abs_of_nonneg (le_of_not_gt h),mul_one]

/-- The signed measure duality in §§1,5 and 7, simultaneously for all
tests on a fixed observation and with a sign-valued maximizer. -/
theorem duality (F : Finset α) (z : α → ℝ) (o : α → β) :
    IsGreatest {r : ℝ | ∃ g : β → ℝ,(∀ b,|g b|≤1) ∧ r=|score F z o g|} (best F z o) := by
  obtain ⟨hg,he⟩ := attained F z o
  refine ⟨⟨_,hg,?_⟩,?_⟩
  · rw [he,abs_of_nonneg (show 0≤best F z o from sum_nonneg fun _ _ => abs_nonneg _)]
  rintro r ⟨g,hg',rfl⟩
  exact optimal hg'

theorem total_bound (F : Finset α) (z : α → ℝ) (o : α → β) :
    best F z o ≤ ∑ a ∈ F,|z a| := by
  obtain ⟨hg,he⟩ := attained F z o
  rw [←he,score]
  apply sum_le_sum
  intro a _
  apply (le_abs_self _).trans
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hg _)

end
end RoughParity
end
