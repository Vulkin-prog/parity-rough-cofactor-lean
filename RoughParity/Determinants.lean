module

/- Adapted from split-quartic-moments-lean, QuarticMoments/Determinants.lean, by Brice Pouly.
   Apache-2.0, commit 9c94bd7d785602a849cf9ab56f88b62dda1c8982. See docs/reuse.json. -/

public import RoughParity.LocalNorm

/-! # The exact divisor loss by local recursion -/
open Finset
namespace RoughParity
public section
variable {p n d B : ℕ} {α : Type} {S : Finset α} {x y : α → ℤ}

theorem prime_clusters (hp : p.Prime) (hd : Squarefree d)
    (hs : ∀ a ∈ S, (p:ℤ)^n ∣ x a^2-d*y a^2)
    (hb : ∀ T ⊆ S, (∀ a ∈ T, ∀ b ∈ T, (p:ℤ)^n ∣ 2*(x a*y b-x b*y a)) → #T ≤ B) :
    #S ≤ (n+1)*B := by
  induction n using Nat.twoStepInduction generalizing S x y with
  | zero =>
    simpa using hb _ Subset.rfl (fun _ _ _ _ => by simp)
  | one =>
    rw [show (1+1)*B=B+B by ring]
    by_cases h : ∃ a ∈ S, ¬ (p:ℤ) ∣ y a
    · obtain ⟨a,ha,hy⟩ := h
      exact two_classes hp (hs a ha) hy (fun z hz => ⟨hs z hz,.inl rfl⟩) hb
    push Not at h
    apply le_trans _ (Nat.le_add_right _ _)
    apply hb _ Subset.rfl
    intro a ha b hb'
    rw [pow_one]
    exact dvd_mul_of_dvd_right (dvd_sub (dvd_mul_of_dvd_right (h b hb') _)
      (dvd_mul_of_dvd_right (h a ha) _)) _
  | more n ih _ =>
    rw [show (n+2+1)*B=(n+1)*B+(B+B) by ring]
    have h₀ (a) (ha : a ∈ S) : (p:ℤ)^2 ∣ x a^2-d*y a^2 :=
      (pow_dvd_pow _ (show 2 ≤ n+2 by omega)).trans (hs _ ha)
    refine count_cases (fun a => (p:ℤ) ∣ y a) ?_ ?_
    · intro V hv
      let f (z : ℤ) := z / (p:ℤ)
      have hy (a) (ha : a ∈ V) : (p:ℤ)*f (y a) = y a := Int.mul_ediv_cancel' (hv _ ha).2
      have hx (a) (ha : a ∈ V) : (p:ℤ)*f (x a) = x a := by
        apply Int.mul_ediv_cancel'
        by_contra hn
        exact primitive_y hp ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans
          (h₀ a (hv a ha).1)) hn (hv a ha).2
      refine ih (x:=fun a => f (x a)) (y:=fun a => f (y a)) ?_ ?_
      · intro a ha
        have h := hs a (hv a ha).1
        rw [show n+2=2+n by omega,pow_add,← hx a ha,← hy a ha] at h
        apply (mul_dvd_mul_iff_left (pow_ne_zero 2 (show (p:ℤ)≠0 by exact_mod_cast hp.ne_zero))).mp
        convert h using 1
        ring
      intro T ht hc
      refine hb _ (fun a ha => (hv _ (ht ha)).1) ?_
      intro a ha b hb'
      rw [show n+2=2+n by omega,pow_add,← hx a (ht ha),← hx b (ht hb'),
        ← hy a (ht ha),← hy b (ht hb')]
      convert mul_dvd_mul (dvd_refl ((p:ℤ)^2)) (hc _ ha _ hb') using 1
      ring
    intro V hv
    apply count_nonempty
    rintro ⟨a,ha⟩
    exact two_classes hp (hs _ (hv a ha).1) (hv a ha).2
      (fun z hz => ⟨hs _ (hv z hz).1,.inr (primitive_x hp hd (h₀ _ (hv z hz).1) (hv z hz).2)⟩)
      (fun T ht => hb T (fun a ha => (hv _ (ht ha)).1))

/-- If every subfamily with all doubled determinants divisible by n has
size at most B, the full family of norms divisible by n has size at most τ(n) B. -/
theorem divisor_clusters (hn : n ≠ 0) (hd : Squarefree d)
    (hs : ∀ a ∈ S, (n:ℤ) ∣ x a^2-d*y a^2)
    (hb : ∀ T ⊆ S, (∀ a ∈ T, ∀ b ∈ T, (n:ℤ) ∣ 2*(x a*y b-x b*y a)) → #T ≤ B) :
    #S ≤ #n.divisors*B := by
  induction n using Nat.recOnPrimeCoprime generalizing S B with
  | zero => contradiction
  | prime_pow p n hp =>
    rw [Nat.divisors_prime_pow hp,card_map,card_range]
    simp only [Nat.cast_pow] at hs hb
    exact prime_clusters hp hd hs hb
  | coprime a b ha hb' hc ia ib =>
    rw [hc.card_divisors_mul,mul_assoc]
    simp only [Nat.cast_mul] at hs hb
    refine ia (by omega) (fun u hu => (dvd_mul_right _ _).trans (hs u hu)) ?_
    intro T ht h₁
    refine ib (by omega) (fun u hu => (dvd_mul_left _ _).trans (hs u (ht hu))) ?_
    intro V hv h₂
    apply hb V (Subset.trans hv ht)
    intro u hu v hvs
    rw [← Nat.cast_mul,Int.natCast_dvd]
    exact hc.mul_dvd_of_dvd_of_dvd (Int.natCast_dvd.mp (h₁ u (hv hu) v (hv hvs)))
      (Int.natCast_dvd.mp (h₂ u hu v hvs))

end
end RoughParity
