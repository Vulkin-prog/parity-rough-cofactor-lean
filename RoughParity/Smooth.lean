module

public import RoughParity.BasisData
public import RoughParity.Band

/-! # Smooth integers and marked prime divisors on a dyad -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace RoughParity
public section


variable {y : ℝ} {p X n : ℕ}

theorem full_value (hn : 0<n) (hy : (n:ℝ)≤y) : small ⌊y⌋₊.primesLE n = n := by
  symm
  apply (Nat.prod_primeFactors_pow_factorization hn.ne').trans
  apply prod_subset
  · intro p h
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp h
    exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd hn hd).trans (Nat.le_floor hy),hp⟩
  intro p _ h
  rw [←Nat.support_factorization,Finsupp.mem_support_iff,not_not] at h
  simp [h]

theorem full_dyad (hy : (2:ℝ)*X≤y) : (smooth X y).card=X := by
  have he : smooth X y=rows X := by
    refine filter_true_of_mem ?_
    intro n h
    obtain ⟨hl,hu⟩ := mem_Ioc.mp h
    exact full_value (by omega) ((by exact_mod_cast hu : (n:ℝ)≤2*X).trans hy)
  rw [he,rows,Nat.card_Ioc]
  omega

theorem band_spec (hy : 16≤y) (hx : y<2*X) (h : p∈band y) :
    p.Prime ∧ p≤X ∧ (p:ℝ)≤y ∧ log y/32<log p := by
  obtain ⟨ha,hb⟩ := mem_sdiff.mp h
  obtain ⟨hc,hp⟩ := Nat.mem_primesLE.mp ha
  have h₁ : (p:ℝ) ≤ (⌊y/4⌋₊:ℝ)+⌊y/4⌋₊ := by exact_mod_cast hc
  have h₂ := Nat.floor_le (by linarith : 0≤y/4)
  refine ⟨hp,Nat.cast_le (α:=ℝ) |>.mp (by linarith),by linarith,?_⟩
  have h₃ : exp (log y/32) < p := lt_of_not_ge
    (fun hg => hb (Nat.mem_primesLE.mpr ⟨Nat.le_floor hg,hp⟩))
  exact (exp_lt_exp.mp (h₃.trans_eq (exp_log (Nat.cast_pos.mpr hp.pos)).symm))

theorem marked_injection (hp : 0<p) (hy : (p:ℝ)≤y) (X : ℕ) :
    (smooth (X/p) y).card ≤ ((smooth X y).filter (p ∣ ·)).card := by
  refine card_le_card_of_injOn (fun n => p*n) ?_ (fun _ _ _ _ h =>
    Nat.eq_of_mul_eq_mul_left hp h)
  intro n hn
  obtain ⟨hr,hs⟩ := mem_filter.mp hn
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hr
  have hn' : 0<n := by omega
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_,?_⟩,?_⟩,dvd_mul_right p n⟩
  · exact (Nat.lt_mul_div_succ X hp).trans_le (Nat.mul_le_mul_left p hl)
  · exact (Nat.mul_le_mul_left p hu).trans (by
      rw [mul_left_comm];exact Nat.mul_le_mul_left _ (Nat.mul_div_le X p))
  · rw [small_mul _ hp hn',full_value hp hy,hs]

end
end RoughParity
end
