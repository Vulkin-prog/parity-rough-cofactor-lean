module

public import RoughParity.BasisData
public import RoughParity.Band

/-! # Keeping the leading constant in the weighted prime sum -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace RoughParity
public section


variable {n p : ℕ}

/-- All prime-power corrections are paid for by a telescoping sum. -/
theorem step_weight (hn : 0<n) :
    log (n+1:ℕ)/(n:ℝ) ≤ weight (n+1)+(potential n-potential (n+1)) := by
  have hn' : (0:ℝ)<n := Nat.cast_pos.mpr hn
  have h := log_le_sub_one_of_pos (show (0:ℝ)<(n+1:ℝ)/n by positivity)
  rw [log_div (by positivity) (by positivity)] at h
  have h₁ : (log ((n:ℝ)+1)-log n)*n≤1 := by field_simp at h;linarith
  have h₂ : log ((n:ℝ)+1)-log n≤1 := by
    apply le_of_mul_le_mul_right _ hn'
    linarith [show (1:ℝ)≤n by exact_mod_cast hn]
  unfold weight potential
  push_cast
  field_simp
  linarith

theorem all_powers (hn : 0<n) :
    (∑ p ∈ n.primesLE,log p/(↑(p-1:ℕ):ℝ)) ≤ (∑ p ∈ n.primesLE,weight p)+2 := by
  let F := fun p => potential (p-1)-potential p
  have hstep (p : ℕ) (hp : 1<p) : log p/(↑(p-1:ℕ):ℝ) ≤ weight p+F p := by
    cases p with
    | zero => omega
    | succ p => exact step_weight (n:=p) (by omega)
  apply (sum_le_sum (s:=n.primesLE) (fun p hp => hstep p (Nat.mem_primesLE.mp hp).2.one_lt)).trans
  rw [sum_add_distrib]
  apply add_le_add le_rfl
  have hs : n.primesLE ⊆ Ioc 1 n := fun _ h => mem_Ioc.mpr
    ⟨(Nat.mem_primesLE.mp h).2.one_lt,(Nat.mem_primesLE.mp h).1⟩
  apply le_trans (sum_le_sum_of_subset_of_nonneg hs ?_)
  · have ht : ∑ p ∈ Ioc 1 n,F p=potential 1-potential n := by
      clear hs
      induction n,hn using Nat.le_induction with
      | base => simp
      | succ k hk ih => rw [sum_Ioc_succ_top hk,ih];simp [F]
    have hp : 0≤potential n := div_nonneg
      (add_nonneg (log_natCast_nonneg n) (by norm_num)) (Nat.cast_nonneg _)
    rw [ht]
    have : potential 1=2 := by simp [potential]
    linarith
  intro p h _
  have hp := (mem_Ioc.mp h).1
  have hb : weight p≤log p/(↑(p-1:ℕ):ℝ) :=
    div_le_div_of_nonneg_left (log_natCast_nonneg p) (Nat.cast_pos.mpr (by omega))
      (Nat.cast_le.mpr (by omega))
  linarith [hstep p hp]

theorem factorial_primes (_hn : 0<n) :
    n.factorial.primeFactors=n.primesLE := by
  ext p
  rw [Nat.mem_primeFactors,Nat.mem_primesLE]
  exact ⟨fun h => ⟨(Nat.Prime.dvd_factorial h.1).mp h.2.1,h.1⟩,
    fun h => ⟨h.2,Nat.dvd_factorial h.2.pos h.1,Nat.factorial_ne_zero n⟩⟩

end
end RoughParity
end
