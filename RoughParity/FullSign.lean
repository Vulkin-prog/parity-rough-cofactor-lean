module

public import RoughParity.Sampling

/-! # Deducing prediction at every logarithmic rate from reconstruction -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace RoughParity
@[expose] public section


variable {X : ℕ} {C H : ℝ}

theorem recovery_score (T : ℕ → ℕ) {a : ℕ → ℝ} (ha : ∀ n,0<n → |a n|=1) (X : ℕ) :
    X-best (rows X) a T ≤ (ambiguous X T).card ∧ best (rows X) a T ≤ X := by
  have hr : (rows X).card=X := by rw [rows,Nat.card_Ioc];omega
  have hv (n) (hn : n∈rows X) : |a n|=1 := ha n ((Nat.zero_le X).trans_lt (mem_Ioc.mp hn).1)
  refine ⟨?_,?_⟩
  · let J := rows X \ ambiguous X T
    have hj (n) (h : n∈J) (m) (hm : m∈rows X) (he : T n=T m) : n=m := by
      obtain ⟨hn,h'⟩ := mem_sdiff.mp h
      exact by_contra fun g => h' (mem_filter.mpr ⟨hn,m,hm,g,he⟩)
    have he (n) (hn : n∈J) : |signed (rows X) a T (T n)| = 1 := by
      have hn' := (mem_sdiff.mp hn).1
      let inst : DecidablePred (fun m => T m=T n) := fun _ => Classical.propDecidable _
      rw [signed,sum_eq_single n,hv _ hn']
      · intro m hm hmn
        exact False.elim (hmn (hj _ hn _ (mem_filter.mp hm).1 (mem_filter.mp hm).2.symm).symm)
      exact fun h => False.elim (h (mem_filter.mpr ⟨hn',rfl⟩))
    have hq : (J.card:ℝ)≤best (rows X) a T := by
      rw [←card_image_of_injOn (f:=T) (show Set.InjOn T (↑J) from
        fun n hn m hm => hj _ hn _ (mem_sdiff.mp hm).1)]
      have hi : J.image T⊆(rows X).image T := image_mono T sdiff_subset
      have hh := sum_le_sum_of_subset_of_nonneg (f:=fun b => |signed (rows X) a T b|) hi
        (fun _ _ _ => abs_nonneg _)
      unfold best
      convert le_trans _ hh using 1
      · congr 2;exact Subsingleton.elim _ _

      have hu : ∀ b∈J.image T, |signed (rows X) a T b|=1 := by
        intro b h
        obtain ⟨n,hn,rfl⟩ := mem_image.mp h
        exact he n hn
      rw [sum_congr rfl hu]
      simp
    have h₁ : J.card+(ambiguous X T).card=X := (card_sdiff_add_card_eq_card
      (show ambiguous X T ⊆ rows X from filter_subset _ _)).trans hr
    linarith [show (J.card:ℝ)+(ambiguous X T).card=X by exact_mod_cast h₁]
  apply (total_bound _ _ _).trans
  rw [sum_congr rfl hv]
  simp [hr]

/-- The unlabelled quartic observation predicts any sequence of row signs
with an explicit rate, uniformly over those signs. -/
theorem product_predicts (hc : 0<C) (hh : 0<H) :
    ∃ K : ℝ,∀ᶠ X : ℕ in atTop,∀ a : ℕ → ℝ,(∀ n,0<n → |a n|=1) →
      1-best (rows X) a (four C X)/X ≤ K/(log X)^H := by
  obtain ⟨K,hK⟩ := quartic_reconstruction hc hh
  refine ⟨K,?_⟩
  filter_upwards [hK,eventually_gt_atTop 0] with X h hx
  intro a ha
  have hp : (0:ℝ)<X := by positivity
  rw [show (1:ℝ)=X/(X:ℝ) from (div_self hp.ne').symm,←sub_div,div_le_iff₀ hp,div_mul_eq_mul_div]
  exact (recovery_score _ ha X).1.trans h

end
end RoughParity
end
