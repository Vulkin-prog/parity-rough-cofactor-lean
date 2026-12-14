module

public import RoughParity.BasisData
public import RoughParity.Duality
public import RoughParity.Density

/-! # Predicting an arbitrary sign when a neighbouring reading is complete -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace RoughParity
public section


variable {z : ℝ} {X n : ℕ} {a : ℕ → ℝ}

theorem full_neighbour (hn : n∈rows X) (h : X<(readers z n).1) :
    (readers z n).1=n+1 := by
  have hd : (readers z n).1 ∣ n+1 := small_dvd ⌊z⌋₊.primesLE (n+1)
  obtain ⟨k,hk⟩ := hd
  have hu := (mem_Ioc.mp hn).2
  have h₀ : k≠0 := by intro g;rw [g,mul_zero] at hk;omega
  by_cases he : k=1
  · simpa [he] using hk.symm
  have hh := Nat.mul_le_mul_left (readers z n).1 (by omega : 2≤k)
  omega

theorem revealed_card (X : ℕ) (z : ℝ) : (smooth X z).card ≤ (revealed X z).card+1 := by
  have hi : smooth X z ⊆ insert (X+1) ((revealed X z).image (·+1)) := by
    intro m h
    obtain ⟨hr,he⟩ := mem_filter.mp h
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hr
    rw [mem_insert]
    by_cases hm : m=X+1
    · exact .inl hm
    refine .inr (mem_image.mpr ⟨m-1,mem_filter.mpr ⟨mem_Ioc.mpr (by omega),?_⟩,by omega⟩)
    change X<small ⌊z⌋₊.primesLE (m-1+1)
    rw [show m-1+1=m by omega,he]
    exact hl
  exact (card_le_card hi).trans ((card_insert_le _ _).trans
    (Nat.add_le_add_right card_image_le _))

theorem first_payoff (ha : ∀ n,0<n → |a n|=1) (X : ℕ) (z : ℝ) :
    score (rows X) a (readers z) (firstTest X a)=(revealed X z).card := by
  have he : score (rows X) a (readers z) (firstTest X a) =
      ∑ n ∈ rows X,if X<(readers z n).1 then (1:ℝ) else 0 := by
    apply sum_congr rfl
    intro n hn
    have hl := (mem_Ioc.mp hn).1
    unfold firstTest
    split
    next h =>
      rw [full_neighbour hn h,Nat.add_sub_cancel,←sq,←sq_abs,ha n (by omega),one_pow]
    next => rw [mul_zero]
  rw [he,←sum_filter,revealed]
  simp

/-- Entirely explicit lower bound from the first coordinate alone.
The single lost row accounts for shifting the endpoint. -/
theorem prediction_lower (ha : ∀ n,0<n → |a n|=1) (hx : 0<X) (z : ℝ) :
    ((smooth X z).card:ℝ) ≤ best (rows X) a (readers z)+1 := by
  have hg : ∀ b,|firstTest X a b|≤1 := by
    intro b
    unfold firstTest
    split
    next h =>
      exact (ha _ (by omega)).le
    next => simp
  have hb := optimal (F:=rows X) (z:=a) (o:=readers z) hg
  rw [first_payoff ha,abs_of_nonneg (Nat.cast_nonneg _)] at hb
  exact (by exact_mod_cast revealed_card X z :
    ((smooth X z).card:ℝ) ≤ (revealed X z).card+1).trans (by linarith)

end
end RoughParity
end
