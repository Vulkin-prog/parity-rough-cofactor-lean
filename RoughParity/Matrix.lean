module

public import RoughParity.BasisData
public import RoughParity.Square

/-! # An elementary operator bound from the row sums of a Gram matrix -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace RoughParity
public section


open scoped ComplexConjugate
variable {α : Type} {J : Finset α} {N : Finset ℕ}
  {f : α → ℕ → ℂ} {K : ℝ}

theorem entry_symm (N : Finset ℕ) (f : α → ℕ → ℂ) (i j : α) :
    entry N f i j=entry N f j i := by
  rw [entry,entry,← Complex.norm_conj (∑ n ∈ N,f j n*conj (f i n))]
  simp only [map_sum,map_mul,starRingEnd_self_apply,mul_comm]

theorem matrix_sum (N : Finset ℕ) (J : Finset α) (f : α → ℕ → ℂ) (b : α → ℂ) :
    (∑ n ∈ N,‖∑ i ∈ J,b i*f i n‖^2:ℝ) ≤
        ∑ i ∈ J,∑ j ∈ J,‖b i‖*‖b j‖*entry N f i j := by
  have he : ((∑ n ∈ N,‖∑ i ∈ J,b i*f i n‖^2:ℝ):ℂ) =
      ∑ i ∈ J,∑ j ∈ J,b i*conj (b j)*(∑ n ∈ N,f i n*conj (f j n)) := by
    rw [Complex.ofReal_sum]
    apply Eq.trans (b:=∑ n ∈ N,∑ i ∈ J,∑ j ∈ J,b i*f i n*conj (b j*f j n))
    · apply sum_congr rfl
      intro n _
      rw [Complex.ofReal_pow,←Complex.mul_conj',map_sum,sum_mul]
      exact sum_congr rfl (fun _ _ => mul_sum ..)
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by rw [map_mul];ring
  have hh : 0≤∑ n ∈ N,‖∑ i ∈ J,b i*f i n‖^2 := sum_nonneg fun _ _ => sq_nonneg _
  rw [←abs_of_nonneg hh,← Real.norm_eq_abs,← Complex.norm_real,he]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro i _
  apply (norm_sum_le _ _).trans
  exact sum_le_sum fun j _ => by rw [norm_mul,norm_mul,Complex.norm_conj];exact le_rfl

theorem schur (hg : ∀ i ∈ J, ∑ j ∈ J,entry N f i j ≤ K) (b : α → ℂ) :
    (∑ n ∈ N,‖∑ i ∈ J,b i*f i n‖^2) ≤ (∑ i ∈ J,‖b i‖^2)*K := by
  have ha : (∑ i ∈ J,∑ j ∈ J,‖b i‖^2*entry N f i j) ≤ (∑ i ∈ J,‖b i‖^2)*K := by
    rw [sum_mul]
    apply sum_le_sum
    intro i hi
    rw [←mul_sum]
    exact mul_le_mul_of_nonneg_left (hg i hi) (sq_nonneg _)
  have hb : (∑ i ∈ J,∑ j ∈ J,‖b j‖^2*entry N f i j) ≤ (∑ i ∈ J,‖b i‖^2)*K := by
    rw [sum_comm]
    convert ha using 1
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [entry_symm]
  apply (matrix_sum N J f b).trans
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ)<2)
  rw [two_mul ((∑ i ∈ J,‖b i‖^2)*K),mul_sum]
  apply le_trans _ (add_le_add ha hb)
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro j _
  have := mul_nonneg (sq_nonneg (‖b i‖-‖b j‖))
    (show 0≤entry N f i j from norm_nonneg _)
  linarith

end
end RoughParity
end
