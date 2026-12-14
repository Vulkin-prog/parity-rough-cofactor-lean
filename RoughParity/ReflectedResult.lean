module

public import RoughParity.BasisData
public import RoughParity.UniformMirror
public import RoughParity.Products

/-! # Reconstructing the unordered pair with no dependence on the centre -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace RoughParity
public section


variable {C H : ℝ} {X N : ℕ}

theorem cap_le (hx : 0<X) : cap X≤X := by
  apply Nat.cast_le (α:=ℝ) |>.mp
  apply (Nat.floor_le (by positivity : 0≤exp (log X/4))).trans
  apply le_trans _ (exp_log (Nat.cast_pos.mpr hx)).le
  exact exp_le_exp.mpr (by linarith [log_natCast_nonneg X])

theorem cap_saving (ha : admissible C H X) (hx : 0<X) :
    ((cap X:ℝ)^2 * (X:ℝ)^(1/4:ℝ))*(log X)^H ≤ X := by
  have hl : 0<log X := by linarith [ha.2.2.1]
  have hh := ha.2.2.2
  rw [gammaX,div_le_iff₀ hl] at hh
  have hu : (cap X:ℝ) ≤ exp (log X/4) := Nat.floor_le (exp_pos _).le
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hu 2)
      (Real.rpow_nonneg (Nat.cast_nonneg X) (1/4:ℝ))) (Real.rpow_nonneg hl.le H)).trans
  rw [sq,←exp_add,Real.rpow_def_of_pos (Nat.cast_pos.mpr hx),←exp_add,
    Real.rpow_def_of_pos hl,←exp_add]
  exact (exp_le_exp.mpr (by linarith)).trans (exp_log (Nat.cast_pos.mpr hx)).le

/-- Reflected-product reconstruction in §6.2, with a common constant and
a common threshold for all N in the closed interval [3X,4X]. -/
theorem mirror_reconstruction (hc : 0<C) (hh : 0<H) :
    ∃ K : ℝ,∀ᶠ X : ℕ in atTop, ∀ N,3*X≤N → N≤4*X →
      ((unresolved X N (mirror C X N)).card:ℝ) ≤ K*X/(log X)^H := by
  refine ⟨1+(factorCost C H*3+factorCost C H*3),?_⟩
  filter_upwards [eventual_admissible hc hh,eventually_gt_atTop 0,
    uniform_reflected_count (by norm_num : (0:ℝ)<1/4)] with X ha hx hb
  intro N h₁ h₂
  let P := erased C X
  let S := fun n => small P (reflected N n)
  let T := mirror C X N
  have hf : form X 3 (fun i => i) := ⟨fun _ _ _ _ h => h,fun i hi => by
    obtain ⟨_,_⟩ := mem_Ioc.mp hi;dsimp;omega⟩
  have hg := reflected_form h₁ h₂
  have he (n) (hn : n∈rows X) : reflected N n=S n*T n := by
    unfold S T reflected mirror
    rw [←rough_mul _ (hf.2 n hn).1 (hg.2 n hn).1]
    exact (parts _ _).symm
  let Q := reflectPairs X N S T (cap X)
  have hq : budget X H 1 (Q.image Prod.fst) := by
    have hu := (Nat.cast_le.mpr (card_image_le (s:=Q) (f:=Prod.fst)) : (_:ℝ)≤_).trans
      (hb N h₁ h₂ _ (cap_le hx) S T he)
    rw [budget,one_mul]
    exact (mul_le_mul_of_nonneg_right hu (Real.rpow_nonneg (log_natCast_nonneg X) H)).trans
      (cap_saving ha hx)
  rw [le_div_iff₀ (Real.rpow_pos_of_pos (show 0<log X by linarith [ha.2.2.1]) _)]
  apply budget_mono _ (budget_union hq (budget_union (tail_bound ha hf) (tail_bound ha hg)))
  intro n hn
  obtain ⟨hn,m,hm,hnm,hne,ht⟩ := mem_filter.mp hn
  simp only [mem_union]
  by_cases hg' : n∈tail C X (fun i => i) ∨ n∈tail C X (fun i => N-i)
  · exact .inr hg'
  rw [not_or] at hg'
  have hs : S n≤cap X := by
    apply under_cap (small_pos _ _)
    rw [reflected,log_small_mul _ (hf.2 n hn).1 (hg.2 n hn).1]
    linarith [tail_complement hn hg'.1,tail_complement hn hg'.2,log_natCast_nonneg X]
  exact .inl (mem_image.mpr ⟨(n,m),mem_filter.mpr ⟨mem_filter.mpr
    ⟨mem_product.mpr ⟨hn,hm⟩,hs,hnm,ht⟩,hne⟩,rfl⟩)

end
end RoughParity
end
