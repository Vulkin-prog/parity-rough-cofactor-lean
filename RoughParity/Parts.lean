module

public import RoughParity.BasisData
public import RoughParity.Mertens

/-! # The two complementary factors with a finite prime cutoff -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace RoughParity
public section


variable {P : Finset ℕ} {n m p : ℕ}

theorem small_dvd (P : Finset ℕ) (n : ℕ) : small P n ∣ n := by
  by_cases hn : n=0
  · rw [hn];exact dvd_zero _
  have he : n = ∏ p ∈ P ∪ n.primeFactors,p^n.factorization p := by
    apply (Nat.prod_primeFactors_pow_factorization hn).trans
    apply prod_subset subset_union_right
    intro p _ h
    rw [←Nat.support_factorization,Finsupp.mem_support_iff,not_not] at h
    simp [h]
  exact (prod_dvd_prod_of_subset P _ (fun p => p^n.factorization p) subset_union_left :
    small P n ∣ ∏ p ∈ P ∪ n.primeFactors,p^n.factorization p).trans (dvd_of_eq he.symm)

theorem small_pos (P : Finset ℕ) (n : ℕ) : 0<small P n := by
  refine prod_pos fun p _ => ?_
  by_cases hp : p.Prime
  · exact pow_pos hp.pos _
  simp [Nat.factorization_eq_zero_of_not_prime n hp]

theorem parts (P : Finset ℕ) (n : ℕ) : small P n*rough P n=n :=
  Nat.mul_div_cancel' (small_dvd P n)

theorem small_mul (P : Finset ℕ) (hn : 0<n) (hm : 0<m) :
    small P (n*m) = small P n*small P m := by
  simp [small,Nat.factorization_mul hn.ne' hm.ne',pow_add,prod_mul_distrib]

/-- The unlabelled product can be computed after multiplying the forms. -/
theorem rough_mul (P : Finset ℕ) (hn : 0<n) (hm : 0<m) :
    rough P (n*m) = rough P n*rough P m := by
  apply Nat.eq_of_mul_eq_mul_left (small_pos P (n*m))
  rw [parts,small_mul P hn hm,mul_mul_mul_comm,parts,parts]

theorem small_prime (hp : p.Prime) (ha : p∉P) :
    small P p=1 ∧ small (insert p P) p=p := by
  have hs : small P p=1 := by
    apply prod_eq_one
    intro q hq
    have hh : p≠q := by rintro rfl;contradiction
    simp [hp.factorization,hh.symm]
  refine ⟨hs,?_⟩
  unfold small at *
  rw [prod_insert ha,hs,hp.factorization]
  simp

theorem small_off (ha : p∉P) (hd : ¬p∣n) : small (insert p P) n=small P n := by
  rw [small,prod_insert ha,Nat.factorization_eq_zero_of_not_dvd hd,pow_zero,one_mul]
  rfl

end
end RoughParity
end
