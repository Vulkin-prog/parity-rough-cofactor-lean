module

public import RoughParity.BasisData
public import RoughParity.LargeSieve

/-! # The large sieve on an arbitrary selection of rational frequencies -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace RoughParity
public section


variable {x y : ℚ} {D : ℕ}

theorem energy_nn (N : ℕ) (a : ℕ → ℂ) (x : ℚ) : 0≤energy N a x := sq_nonneg _

theorem cross_fraction (hne : x≠y) : 1≤x.den*(y.den:ℝ)*|(x:ℝ)-y| := by
  have hx : (x.den:ℝ)≠0 := Nat.cast_ne_zero.mpr x.den_ne_zero
  have hy : (y.den:ℝ)≠0 := Nat.cast_ne_zero.mpr y.den_ne_zero
  have he : x.den*(y.den:ℝ)*((x:ℝ)-y)=↑(x.num*y.den-y.num*(x.den:ℤ)) := by
    rw [Rat.cast_def,Rat.cast_def]
    push_cast
    field_simp
  have hh : x.num*y.den-y.num*(x.den:ℤ)≠0 := by
    intro h
    rw [h,Int.cast_zero] at he
    exact hne (Rat.cast_injective (sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left
      (mul_ne_zero hx hy))))
  have h : 1≤|x.num*y.den-y.num*(x.den:ℤ)| := by rw [le_abs];omega
  rw [←abs_of_nonneg (by positivity : (0:ℝ)≤x.den*y.den),←abs_mul,he]
  exact_mod_cast h

/-- Farey fractions of denominator at most D, without a primitivity
hypothesis on the original representation. Each frequency is counted once. -/
theorem rational_sieve (J : Finset ℚ) (hb : ∀ x ∈ J,0≤x ∧ x≤1 ∧ x.den≤D)
    (N : ℕ) (a : ℕ → ℂ) :
    (∑ x ∈ J,energy N a x) ≤ 2*((N:ℝ)+D^2*(1+log ((D:ℝ)^2))) *
      ∑ n ∈ range N,‖a n‖^2 := by
  let F := J.image (fun x : ℚ => (x:ℝ))
  have hr : ∀ x ∈ F,0≤x ∧ x≤1 := by
    intro x h
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    exact ⟨by exact_mod_cast (hb _ hy).1,by exact_mod_cast (hb _ hy).2.1⟩
  have hs : ∀ x ∈ F,∀ y ∈ F,x≠y → 1≤((D^2:ℕ):ℝ)*|x-y| := by
    intro x hx y hy he
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    apply (cross_fraction (x:=u) (y:=v) (fun h => he (by rw [h]))).trans
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    rw [sq]
    exact_mod_cast Nat.mul_le_mul (hb _ hu).2.2 (hb _ hv).2.2
  have h := large_sieve hr hs N a
  rw [show F=J.image (fun x : ℚ => (x:ℝ)) from rfl,sum_image Rat.cast_injective.injOn,
    Nat.cast_pow] at h
  exact h

end
end RoughParity
end
