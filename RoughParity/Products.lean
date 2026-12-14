module

public import RoughParity.Projection

/-! # Passing to products without independence assumptions -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace RoughParity
@[expose] public section


variable {C H : ℝ} {X K k e R A B : ℕ} {U f g h j : ℕ → ℕ}

theorem log_small_mul (P : Finset ℕ) {m n : ℕ} (hm : 0<m) (hn : 0<n) :
    log (small P (m*n)) = log (small P m) + log (small P n) := by
  rw [small_mul _ hm hn,Nat.cast_mul,log_mul
    (Nat.cast_ne_zero.mpr (small_pos _ _).ne') (Nat.cast_ne_zero.mpr (small_pos _ _).ne')]

theorem tail_complement {n : ℕ} (hn : n∈rows X) (ht : n∉tail C X f) :
    log (small (erased C X) (f n)) ≤ log X/16 :=
  le_of_not_gt (fun he => ht (mem_filter.mpr ⟨hn,he⟩))

theorem two_projection (ha : admissible C H X)
    (hf : form X K f) (hg : form X K g)
    (hd : squareData (rows X) (fun n => f n*g n) U k e R A B) :
    budget X H ((B*(e*A+1):ℕ)+(factorCost C H*K+factorCost C H*K))
      (ambiguous X (fun n => rough (erased C X) (f n)*rough (erased C X) (g n))) := by
  apply projection ha hd _ (budget_union (tail_bound ha hf) (tail_bound ha hg))
  · intro n hn ht
    rw [mem_union,not_or] at ht
    rw [log_small_mul _ (hf.2 n hn).1 (hg.2 n hn).1]
    linarith [tail_complement hn ht.1,tail_complement hn ht.2,log_natCast_nonneg X]
  · exact fun n hn => (rough_mul _ (hf.2 n hn).1 (hg.2 n hn).1).symm

theorem four_projection (ha : admissible C H X)
    (hf : form X K f) (hg : form X K g) (hh : form X K h) (hj : form X K j)
    (hd : squareData (rows X) (fun n => f n*g n*(h n*j n)) U k e R A B) :
    budget X H ((B*(e*A+1):ℕ)+((factorCost C H*K+factorCost C H*K)+
      (factorCost C H*K+factorCost C H*K)))
      (ambiguous X (fun n => rough (erased C X) (f n)*rough (erased C X) (g n)*
        (rough (erased C X) (h n)*rough (erased C X) (j n)))) := by
  apply projection ha hd _ (budget_union
    (budget_union (tail_bound ha hf) (tail_bound ha hg))
    (budget_union (tail_bound ha hh) (tail_bound ha hj)))
  · intro n hn ht
    simp only [mem_union,not_or] at ht
    have a := (hf.2 n hn).1
    have b := (hg.2 n hn).1
    have c := (hh.2 n hn).1
    have d := (hj.2 n hn).1
    rw [log_small_mul _ (Nat.mul_pos a b) (Nat.mul_pos c d),
      log_small_mul _ a b,log_small_mul _ c d]
    linarith [tail_complement hn ht.1.1,tail_complement hn ht.1.2,
      tail_complement hn ht.2.1,tail_complement hn ht.2.2]
  · intro n hn
    have a := (hf.2 n hn).1
    have b := (hg.2 n hn).1
    have c := (hh.2 n hn).1
    have d := (hj.2 n hn).1
    rw [rough_mul _ (Nat.mul_pos a b) (Nat.mul_pos c d),rough_mul _ a b,rough_mul _ c d]

end
end RoughParity
end
