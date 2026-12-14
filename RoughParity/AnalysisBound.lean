module

public import RoughParity.Matrix

/-! # Finite duality in the large sieve -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace RoughParity
@[expose] public section


open scoped ComplexConjugate
variable {α : Type} {J : Finset α} {N : Finset ℕ} {f : α → ℕ → ℂ} {K : ℝ}

theorem dual_bound (hk : 0≤K) (hg : ∀ i ∈ J, ∑ j ∈ J,entry N f i j ≤ K)
    (a : ℕ → ℂ) :
    (∑ i ∈ J,‖∑ n ∈ N,a n*f i n‖^2) ≤ K*∑ n ∈ N,‖a n‖^2 := by
  let g i := ∑ n ∈ N,a n*f i n
  let b i := conj (g i)
  let D := ∑ i ∈ J,‖g i‖^2
  let v n := ∑ i ∈ J,b i*f i n
  have he : (D:ℂ)=∑ n ∈ N,a n*v n := by
    rw [show (D:ℂ)=∑ i ∈ J,((‖g i‖^2:ℝ):ℂ) by simp [D]]
    simp only [v,Finset.mul_sum,Complex.ofReal_pow,←Complex.mul_conj']
    rw [sum_comm (s:=N)]
    apply sum_congr rfl
    intro i _
    rw [show g i=∑ n ∈ N,a n*f i n from rfl,sum_mul]
    exact sum_congr rfl fun _ _ => by unfold b g;ring
  have hd : 0≤D := sum_nonneg fun _ _ => sq_nonneg _
  change D ≤ _
  by_cases hp : D=0
  · rw [hp];exact mul_nonneg hk (sum_nonneg fun _ _ => sq_nonneg _)
  have hv : (∑ n ∈ N,‖v n‖^2) ≤ D*K := by
    simpa only [v,D,b,Complex.norm_conj] using schur hg b
  have ha : D≤∑ n ∈ N,‖a n‖*‖v n‖ := by
    rw [←abs_of_nonneg hd,← Real.norm_eq_abs,← Complex.norm_real,he]
    simpa only [norm_mul] using norm_sum_le N (fun n => a n*v n)
  apply le_of_mul_le_mul_left _ (lt_of_le_of_ne hd (Ne.symm hp))
  rw [←sq]
  apply (pow_le_pow_left₀ hd ha 2).trans
  apply (sum_mul_sq_le_sq_mul_sq _ _ _).trans
  exact (mul_le_mul_of_nonneg_left hv (sum_nonneg (s:=N)
    (f:=fun n => ‖a n‖^2) (fun _ _ => sq_nonneg _))).trans_eq (by ring)

end
end RoughParity
end
