module

public import RoughParity.BasisData
public import RoughParity.Scales

/-! # The cost of all repeated representations of a rational frequency -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace RoughParity
public section


variable {h Q d q N : ℕ} {M : Finset ℕ} {x : ℚ}

theorem denominator (hx : x∈frequencies q) : 0<x ∧ x<1 ∧ x.den∣q ∧ x.den≠1 := by
  obtain ⟨r,hr,rfl⟩ := mem_image.mp hx
  obtain ⟨hl,hu⟩ := mem_Ico.mp hr
  have hq : 0<q := by omega
  have hp : 0<(r:ℚ)/q := by positivity
  have ht : (r:ℚ)/q<1 := (div_lt_one (by positivity : (0:ℚ)<q)).mpr (by exact_mod_cast hu)
  have hd := Rat.den_dvd r q
  rw [Rat.divInt_eq_div,Int.cast_natCast,Int.cast_natCast,Int.natCast_dvd_natCast] at hd
  refine ⟨hp,ht,hd,?_⟩
  intro h
  have he := (Rat.den_eq_one_iff _).mp h
  have hg : 1≤((r:ℚ)/q).num := Rat.num_pos.mpr hp
  exact ht.not_ge (by rw [←he];exact_mod_cast hg)

theorem rational_range (hm : moduli M h Q) (hx : x∈M.biUnion frequencies) :
    0≤x ∧ x≤1 ∧ h≤x.den ∧ x.den≤Q := by
  obtain ⟨q,hq,hh⟩ := mem_biUnion.mp hx
  obtain ⟨hl,hu,hd,he⟩ := denominator hh
  obtain ⟨p,hp,hf⟩ := Nat.exists_prime_and_dvd he
  obtain ⟨ha,hb,hc⟩ := hm q hq
  exact ⟨hl.le,hu.le,(hc p hp (hf.trans hd)).trans (Nat.le_of_dvd x.den_pos hf),
    (Nat.le_of_dvd ha hd).trans hb⟩

theorem multiples_price (hd : 0<d) (hm : ∀ q ∈ M,0<q ∧ q≤Q ∧ d∣q) :
    (∑ q ∈ M,(q:ℝ)⁻¹) ≤ (1+log Q)/d := by
  calc
    _ ≤ ∑ i ∈ Icc 1 Q,(i:ℝ)⁻¹/d := by
      apply sum_le_sum_of_injOn (fun q => q/d)
      · intro q hq r hr he
        exact (Nat.mul_div_cancel' (hm _ hq).2.2).symm.trans
          ((congrArg (d * ·) he).trans (Nat.mul_div_cancel' (hm _ hr).2.2))
      · intro i h
        obtain ⟨q,hq,rfl⟩ := mem_image.mp h
        obtain ⟨hl,hu,h⟩ := hm q hq
        exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hl h) hd,(Nat.div_le_self _ _).trans hu⟩
      · intro q hq
        rw [div_eq_mul_inv,←mul_inv,←Nat.cast_mul,Nat.div_mul_cancel (hm _ hq).2.2]
      · intros;positivity
    _ ≤ _ := by
      rw [←sum_div]
      have ht := harmonic_le_one_add_log Q
      rw [harmonic_eq_sum_Icc] at ht
      push_cast at ht
      exact div_le_div_of_nonneg_right ht (Nat.cast_nonneg _)

end
end RoughParity
end
