module

public import RoughParity.BasisData
public import RoughParity.Tail

/-! # One-sided projection of the ordered-pair estimate -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace RoughParity
public section


variable {C H L : ℝ} {X k e R A B : ℕ} {P U T : ℕ → ℕ} {G : Finset ℕ}

theorem cap_bound (ha : admissible C H X) :
    (cap X:ℝ)^2 * (log X)^H ≤ X := by
  have hl : 0<log X := by linarith [ha.2.2.1]
  have hx : 0<X := Nat.pos_of_ne_zero (by intro h;rw [h] at hl;simp at hl)
  have hh := ha.2.2.2
  rw [gammaX,div_le_iff₀ hl] at hh
  have hu : (cap X:ℝ) ≤ exp (log X/4) := Nat.floor_le (exp_pos _).le
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hu 2)
    (Real.rpow_nonneg hl.le H)).trans
  rw [sq,←exp_add,Real.rpow_def_of_pos hl,←exp_add]
  apply le_trans _ (exp_log (Nat.cast_pos.mpr hx)).le
  exact exp_le_exp.mpr (by linarith)

theorem under_cap {s : ℕ} (hs : 0<s) (h : log s ≤ log X/4) : s ≤ cap X := by
  apply Nat.le_floor
  exact (exp_log (Nat.cast_pos.mpr hs)).symm.le.trans (exp_le_exp.mpr h)

/-- An upper bound on the number of exceptional rows needs information
about the removed factor at the tested row alone. -/
theorem projection (ha : admissible C H X) (hd : squareData (rows X) P U k e R A B)
    (ht : ∀ n ∈ rows X,T n=rough (erased C X) (P n))
    (hg : budget X H L G)
    (hm : ∀ n ∈ rows X,n∉G → log (small (erased C X) (P n)) ≤ log X/4) :
    budget X H ((B*(e*A+1):ℕ)+L) (ambiguous X T) := by
  let S := fun n => small (erased C X) (P n)
  have hf (i) (hi : i∈rows X) : P i=S i*T i := by rw [ht i hi];exact (parts _ _).symm
  let Q := collisions (rows X) S T (cap X)
  have hb : budget X H (B*(e*A+1):ℕ) (Q.image Prod.fst) := by
    have hz : (Q.image Prod.fst).card ≤ B*(e*A+1)*cap X^2 :=
      card_image_le.trans (quadratic_bound hd hf _)
    unfold budget
    apply (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hz : (_:ℝ)≤_)
      (Real.rpow_nonneg (log_natCast_nonneg X) H)).trans
    rw [Nat.cast_mul,Nat.cast_pow,mul_assoc]
    exact mul_le_mul_of_nonneg_left (cap_bound ha) (Nat.cast_nonneg _)
  apply budget_mono _ (budget_union hb hg)
  intro n hn
  obtain ⟨h₁,m,h₂,hnm,he⟩ := mem_filter.mp hn
  by_cases h : n∈G
  · exact mem_union_right _ h
  exact mem_union_left _ (mem_image.mpr ⟨(n,m),mem_filter.mpr ⟨mem_product.mpr ⟨h₁,h₂⟩,
    under_cap (small_pos _ _) (hm n h₁ h),hnm,he⟩,rfl⟩)

end
end RoughParity
end
