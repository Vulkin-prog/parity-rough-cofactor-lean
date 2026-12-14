module

public import RoughParity.BasisData
public import RoughParity.Orthogonality

/-! # Residue histograms, including the principal frequency -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace RoughParity
public section


open scoped ComplexConjugate
variable {A : Finset ℕ} {N q : ℕ}

theorem hist_mass (A : Finset ℕ) (hq : 0<q) :
    ∑ r ∈ range q,hist A q r=A.card := by
  unfold hist
  rw [←Nat.cast_sum,←card_eq_sum_card_fiberwise (fun i _ => mem_range.mpr (Nat.mod_lt i hq))]

theorem hist_square (A : Finset ℕ) (hq : 0<q) :
    ∑ n ∈ A,hist A q (n%q) = ∑ r ∈ range q,hist A q r^2 := by
  rw [←sum_fiberwise_of_maps_to (g:=fun i => i%q) (t:=range q)
    (fun i _ => mem_range.mpr (Nat.mod_lt i hq))]
  apply sum_congr rfl
  intro r _
  rw [sum_congr rfl (g:=fun _ => hist A q r) (fun n hn => by rw [(mem_filter.mp hn).2])]
  simp [sq,hist]

theorem flag_sum (ha : A⊆range N) (f : ℕ → ℂ) :
    (∑ n ∈ range N,flag A n*f n) = ∑ n ∈ A,f n := by
  simp only [flag,ite_mul,one_mul,zero_mul,←sum_filter]
  rw [filter_mem_eq_inter,inter_eq_right.mpr ha]

theorem parseval (ha : A⊆range N) (hq : 0<q) :
    ∑ r ∈ range q,energy N (flag A) ((r:ℚ)/q) =
      q * ∑ r ∈ range q,hist A q r^2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul,←hist_square A hq,Complex.ofReal_sum,Complex.ofReal_sum,mul_sum]
  have he (r : ℕ) : (energy N (flag A) ((r:ℚ)/q):ℂ) =
      ∑ m ∈ A,∑ n ∈ A,character ((r:ℝ)/q) n*conj (character ((r:ℝ)/q) m) := by
    rw [energy,flag_sum ha,Complex.ofReal_pow,←Complex.mul_conj',map_sum,mul_sum]
    push_cast
    exact sum_congr rfl fun _ _ => sum_mul ..
  simp_rw [he]
  rw [sum_comm]
  apply sum_congr rfl
  intro m _
  rw [sum_comm]
  simp_rw [char_ortho hq]
  rw [←sum_filter]
  simp [hist,mul_comm]

end
end RoughParity
end
