module

public import RoughParity.BasisData
public import RoughParity.Necessary

/-! # Exact uniqueness at the endpoint of an interval of width X -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace RoughParity
public section


variable {X n m k M : ℕ} {z : ℝ} {P : Finset ℕ}

theorem dyad_eq (hn : n∈rows X) (hm : m∈rows X) (hk : X≤k)
    (he : n≡m [MOD k]) : n=m := by
  obtain ⟨_,_⟩ := mem_Ioc.mp hn
  obtain ⟨_,_⟩ := mem_Ioc.mp hm
  rcases lt_trichotomy n m with h|h|h
  · have := Nat.le_of_dvd (by omega) ((Nat.modEq_iff_dvd' h.le).mp he)
    omega
  · exact h
  have := Nat.le_of_dvd (by omega) ((Nat.modEq_iff_dvd' h.le).mp he.symm)
  omega

theorem divisor_congruence {f : ℕ → ℕ} (hf : ∀ n,f n ∣ n) (he : f n=f m) :
    n≡m [MOD f n] :=
  (Nat.modEq_zero_iff_dvd.mpr (hf n)).trans
    (Nat.modEq_zero_iff_dvd.mpr (by rw [he];exact hf m)).symm

theorem rough_dvd (P : Finset ℕ) (n : ℕ) : rough P n ∣ n :=
  ⟨small P n,by rw [mul_comm,parts]⟩

/-- Both the equality endpoint and a noncoprime modulus are allowed. -/
theorem observation_unique (hn : n∈rows X) (hm : m∈rows X)
    (hl : X≤(rough P n).lcm M) (he : observation P M n=observation P M m) : n=m := by
  obtain ⟨hr,hq⟩ := Prod.mk.inj he
  exact dyad_eq hn hm hl (Nat.modEq_and_modEq_iff_modEq_lcm.mp
    ⟨divisor_congruence (rough_dvd P) hr,hq⟩)

theorem site_congruence (hk : k=1 ∨ k=2) (he : small P (3*n+k)=small P (3*m+k)) :
    n≡m [MOD small P (3*n+k)] := by
  have hc : (3*n+k).Coprime 3 := by
    apply Nat.Coprime.symm
    rw [Nat.prime_three.coprime_iff_not_dvd]
    rcases hk with rfl|rfl <;> omega
  exact Nat.ModEq.cancel_left_of_coprime (hc.of_dvd_left (small_dvd P _))
    (Nat.ModEq.add_right_cancel' k (divisor_congruence (small_dvd P) he))

/-- Recovery in Theorem 7.2 against every row of the full dyad,
including the exact period X and non-coprime readings. -/
theorem exact_triple (hn : n∈rows X) (hm : m∈rows X) (hl : X≤period (readers z n))
    (he : readers z n=readers z m) : n=m := by
  unfold readers at he
  obtain ⟨ha,he⟩ := Prod.mk.inj he
  obtain ⟨hb,hc⟩ := Prod.mk.inj he
  exact dyad_eq hn hm hl (Nat.modEq_and_modEq_iff_modEq_lcm.mp
    ⟨Nat.ModEq.add_right_cancel' 1 (divisor_congruence (small_dvd _) ha),
      Nat.modEq_and_modEq_iff_modEq_lcm.mp
        ⟨site_congruence (Or.inl rfl) hb,site_congruence (Or.inr rfl) hc⟩⟩)

end
end RoughParity
end
