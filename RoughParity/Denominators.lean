module

public import RoughParity.BasisData
public import RoughParity.Aliases

/-! # A simultaneous energy bound over all allowed composite moduli -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace RoughParity
public section


variable {h Q N : ℕ} {M : Finset ℕ}

theorem collect_frequencies (M : Finset ℕ) (e : ℚ → ℝ) :
    ∑ q ∈ M,(∑ x ∈ frequencies q,e x)/q =
    ∑ x ∈ M.biUnion frequencies,(∑ q ∈ M with x∈frequencies q,(q:ℝ)⁻¹)*e x := by
  simp only [Finset.sum_mul,sum_filter,ite_mul,zero_mul]
  rw [sum_comm (s:=M.biUnion frequencies)]
  apply sum_congr rfl
  intro q hq
  have hh : (M.biUnion frequencies).filter (·∈frequencies q)=frequencies q := by
    ext x
    rw [mem_filter,and_iff_right_iff_imp]
    exact fun h => mem_biUnion.mpr ⟨q,hq,h⟩
  rw [←sum_filter,hh,←mul_sum,div_eq_inv_mul]

theorem average_energy (hh : 0<h) (hm : moduli M h Q) (N : ℕ) (a : ℕ → ℂ) :
    (∑ q ∈ M,(∑ x ∈ frequencies q,energy N a x)/q) ≤
      varianceCost h Q N * ∑ n ∈ range N,‖a n‖^2 := by
  rw [collect_frequencies]
  have hs := weighted_sieve (J:=M.biUnion frequencies) hh (Q:=Q)
    (fun _ hx => rational_range hm hx) N a
  have hl : 0≤1+log Q := add_nonneg zero_le_one (log_natCast_nonneg _)
  apply le_trans _ ((mul_le_mul_of_nonneg_left hs hl).trans_eq
    (show (1+log Q)*((Nat.log 2 Q+1:ℝ)*(scaleCost h Q N*∑ n ∈ range N,‖a n‖^2)) =
      varianceCost h Q N * ∑ n ∈ range N,‖a n‖^2 by unfold varianceCost;ring))
  rw [mul_sum]
  apply sum_le_sum
  intro x _
  rw [←mul_div_assoc,mul_div_right_comm]
  apply mul_le_mul_of_nonneg_right _ (energy_nn _ _ _)
  apply multiples_price x.den_pos
  intro q hq
  obtain ⟨ha,hb⟩ := mem_filter.mp hq
  exact ⟨(hm _ ha).1,(hm _ ha).2.1,(denominator hb).2.2.1⟩

end
end RoughParity
end
