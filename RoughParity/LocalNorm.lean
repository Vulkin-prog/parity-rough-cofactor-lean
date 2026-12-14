module

/- Adapted from split-quartic-moments-lean, QuarticMoments/LocalNorm.lean, by Brice Pouly.
   Apache-2.0, commit 9c94bd7d785602a849cf9ab56f88b62dda1c8982. See docs/reuse.json. -/

public import RoughParity.Counting
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.LinearCombination

/-! # Two determinant classes for primitive local norms -/
open Finset
namespace RoughParity
public section
variable {p n d B : ℕ} {a b c u v : ℤ}

theorem int_coprime (hp : p.Prime) (ha : ¬ (p:ℤ) ∣ a) : IsCoprime (p:ℤ) a := by
  rwa [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast,hp.coprime_iff_not_dvd,
    ← Int.natCast_dvd]

/-- At the prime two we allow a factor two in both determinants.
This avoids splitting into additional two-adic classes. -/
theorem one_factor (hp : p.Prime) (hab : (p:ℤ)^n ∣ a*b) (hc : a+b=2*c)
    (hu : n=1 ∨ IsCoprime (p:ℤ) c) : (p:ℤ)^n ∣ 2*a ∨ (p:ℤ)^n ∣ 2*b := by
  rcases hu with rfl|hu
  · rw [pow_one] at hab ⊢
    exact ((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hab).imp
      (fun h => dvd_mul_of_dvd_right h _) (fun h => dvd_mul_of_dvd_right h _)
  rw [← Nat.cast_pow,Int.natCast_dvd,Int.natAbs_mul] at hab
  obtain ⟨i,j,hi,hj,he⟩ := Nat.dvd_mul.mp hab
  have hi' := (Nat.dvd_prime_pow hp).mp (show i ∣ p^n from ⟨j,he.symm⟩)
  have hj' := (Nat.dvd_prime_pow hp).mp (show j ∣ p^n from ⟨i,he.symm.trans (mul_comm _ _)⟩)
  obtain ⟨x,_,rfl⟩ := hi'
  obtain ⟨y,_,rfl⟩ := hj'
  rw [← Int.natCast_dvd,Nat.cast_pow] at hi hj
  rw [← Nat.cast_pow,← he,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow]
  rcases le_total x y with h|h
  · right
    have hh := dvd_add hi ((pow_dvd_pow (p:ℤ) h).trans hj)
    rw [hc] at hh
    exact mul_dvd_mul (hu.pow_left.dvd_of_dvd_mul_right hh) hj
  left
  have hh := dvd_add ((pow_dvd_pow (p:ℤ) h).trans hi) hj
  rw [hc] at hh
  rw [mul_comm ((p:ℤ)^x)]
  exact mul_dvd_mul (hu.pow_left.dvd_of_dvd_mul_right hh) hi

theorem primitive_x (hp : p.Prime) (hd : Squarefree d)
    (hh : (p:ℤ)^2 ∣ u^2-d*v^2) (hv : ¬ (p:ℤ) ∣ v) : ¬ (p:ℤ) ∣ u := by
  intro hu
  have h₁ := dvd_sub (pow_dvd_pow_of_dvd hu 2) hh
  rw [sub_sub_cancel] at h₁
  have h₂ : (p:ℤ)^2 ∣ d := (int_coprime hp hv).pow_right.pow_left.dvd_of_dvd_mul_right h₁
  rw [← Nat.cast_pow,Int.natCast_dvd_natCast,sq] at h₂
  exact hp.ne_one (Nat.isUnit_iff.mp (hd p h₂))

theorem primitive_y (hp : p.Prime)
    (hh : (p:ℤ) ∣ u^2-d*v^2) (hu : ¬ (p:ℤ) ∣ u) : ¬ (p:ℤ) ∣ v := by
  intro hv
  have h₁ := dvd_add hh (dvd_mul_of_dvd_right (dvd_pow hv (by decide : 2 ≠ 0)) (d:ℤ))
  rw [sub_add_cancel] at h₁
  exact hu ((Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow h₁)

variable {α : Type} {S : Finset α} {x y : α → ℤ}

/-- The two sign classes relative to one primitive reference point. -/
theorem two_classes (hp : p.Prime) (h₀ : (p:ℤ)^n ∣ u^2-d*v^2)
    (hv : ¬ (p:ℤ) ∣ v)
    (hs : ∀ a ∈ S, (p:ℤ)^n ∣ x a^2-d*y a^2 ∧ (n=1 ∨ ¬ (p:ℤ) ∣ x a))
    (hb : ∀ T ⊆ S, (∀ a ∈ T, ∀ b ∈ T, (p:ℤ)^n ∣ 2*(x a*y b-x b*y a)) → #T ≤ B) :
    #S ≤ B+B := by
  let C (w : ℤ) (a : α) := (p:ℤ)^n ∣ 2*(x a*v-w*y a)
  have hsign (a) (ha : a ∈ S) : C u a ∨ C (-u) a := by
    obtain ⟨hh,hx⟩ := hs a ha
    apply one_factor (c:=x a*v) hp
    · convert dvd_sub (dvd_mul_of_dvd_left hh (v^2))
        (dvd_mul_of_dvd_left h₀ (y a^2)) using 1
      ring
    · ring
    exact hx.imp_right (fun h => (int_coprime hp h).mul_right (int_coprime hp hv))
  have hc (w : ℤ) (T : Finset α) (ht : ∀ a ∈ T, a ∈ S ∧ C w a) : #T ≤ B := by
    refine hb T (fun a ha => (ht a ha).1) ?_
    intro a ha b hb'
    apply (int_coprime hp hv).pow_left.dvd_of_dvd_mul_right
    convert dvd_sub (dvd_mul_of_dvd_left (show (p:ℤ)^n ∣ 2*(x a*v-w*y a) from (ht a ha).2) (y b))
      (dvd_mul_of_dvd_left (show (p:ℤ)^n ∣ 2*(x b*v-w*y b) from (ht b hb').2) (y a)) using 1
    ring
  exact count_cases (C u) (hc u) (fun T ht => hc (-u) T fun a ha =>
    ⟨(ht a ha).1,(hsign a (ht a ha).1).resolve_left (ht a ha).2⟩)

end
end RoughParity
