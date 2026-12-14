module

public import RoughParity.BasisData
public import RoughParity.Variance

/-! # Rectangular populations on a modular hyperbola -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace RoughParity
public section


variable {q c : ℕ} {p r : ℕ × ℕ}

theorem curve_spec (hc : c.Coprime q) (hp : p∈curve q c) :
    p.1∈range q ∧ p.2∈range q ∧ q.Coprime p.1 ∧ q.Coprime p.2 ∧ p.1*p.2≡c [MOD q] := by
  obtain ⟨hm,he⟩ := mem_filter.mp hp
  obtain ⟨ha,hb⟩ := mem_product.mp hm
  have ht : (p.1*p.2).Coprime q := (Nat.ModEq.gcd_eq he).trans hc
  exact ⟨ha,hb,ht.symm.of_dvd_right (dvd_mul_right _ _),
    ht.symm.of_dvd_right (dvd_mul_left _ _),he⟩

theorem first_inj (hc : c.Coprime q) : Set.InjOn Prod.fst (↑(curve q c) : Set (ℕ × ℕ)) := by
  intro p hp r hr h
  obtain ⟨_,hl,hd,_,he⟩ := curve_spec hc hp
  obtain ⟨_,hu,_,_,ht⟩ := curve_spec hc hr
  rw [←h] at ht
  exact Prod.ext h ((Nat.ModEq.cancel_left_of_coprime hd (he.trans ht.symm)).eq_of_lt_of_lt
    (mem_range.mp hl) (mem_range.mp hu))

theorem second_inj (hc : c.Coprime q) : Set.InjOn Prod.snd (↑(curve q c) : Set (ℕ × ℕ)) := by
  intro p hp r hr h
  obtain ⟨hl,_,_,hd,he⟩ := curve_spec hc hp
  obtain ⟨hu,_,_,_,ht⟩ := curve_spec hc hr
  rw [←h] at ht
  rw [mul_comm] at he ht
  exact Prod.ext ((Nat.ModEq.cancel_left_of_coprime hd (he.trans ht.symm)).eq_of_lt_of_lt
    (mem_range.mp hl) (mem_range.mp hu)) h

theorem curve_size (hq : 0<q) (hc : c.Coprime q) :
    (curve q c).card=q.totient := by
  have hi : (curve q c).image Prod.fst={r∈range q | q.Coprime r} := by
    ext r
    constructor
    · intro h
      obtain ⟨p,hp,rfl⟩ := mem_image.mp h
      obtain ⟨hr,_,ht,_⟩ := curve_spec hc hp
      exact mem_filter.mpr ⟨hr,ht⟩
    intro h
    obtain ⟨hr,ht⟩ := mem_filter.mp h
    obtain ⟨s,hs,he⟩ := Nat.exists_mul_mod_eq_of_coprime c ht.symm hq.ne'
    exact mem_image.mpr ⟨(r,s),mem_filter.mpr ⟨mem_product.mpr ⟨hr,mem_range.mpr hs⟩,he⟩,rfl⟩
  rw [←card_image_of_injOn (first_inj hc),hi,Nat.totient_eq_card_coprime]

end
end RoughParity
end
