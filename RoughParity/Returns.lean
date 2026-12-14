module

public import RoughParity.BasisData
public import RoughParity.Corrections

/-! # Absolute convergence of the sign correction by telescoping return probabilities -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace RoughParity
public section


theorem logBlock_bounds (k : ℕ) : 0<logBlock k ∧ logBlock k≤1/(k+1:ℝ) := by
  have hp : (0:ℝ)<k+1 := by positivity
  refine ⟨log_pos ((one_lt_div hp).mpr (by linarith)),?_⟩
  exact (log_le_sub_one_of_pos (by positivity : 0<((k:ℝ)+2)/(k+1))).trans_eq
    (by field_simp;ring)

theorem return_bounds (j : ℕ) : 0<evenReturn j ∧ evenReturn j≤1 := by
  have hp := Nat.centralBinom_pos j
  unfold evenReturn
  exact ⟨by positivity,(div_le_one (by positivity)).mpr
    (by exact_mod_cast Nat.centralBinom_le_four_pow j)⟩

theorem return_step (j : ℕ) :
    evenReturn (j+1)/(2*j+1:ℝ) = evenReturn j-evenReturn (j+1) := by
  have h : ((j:ℝ)+1)*(j+1).centralBinom=2*(2*j+1:ℝ)*j.centralBinom :=
    by exact_mod_cast Nat.succ_mul_centralBinom_succ j
  unfold evenReturn
  rw [pow_succ]
  field_simp
  linarith

theorem sign_gain_bound (k : ℕ) : 0≤signGain k ∧ |signGain k|≤1 := by
  unfold signGain
  split
  next =>
    have h := return_bounds ((k+1)/2)
    exact ⟨h.1.le,by rw [abs_of_pos h.1];exact h.2⟩
  next => simp

theorem return_telescopes (k : ℕ) :
    signGain k*logBlock k≤evenReturn (k/2)-evenReturn ((k+1)/2) := by
  unfold signGain
  split
  next h =>
    let j := k/2
    rw [show (k+1)/2=j+1 by unfold j;omega]
    change _ ≤ evenReturn j - _
    rw [←return_step,div_eq_mul_one_div]
    apply mul_le_mul_of_nonneg_left _ (return_bounds _).1.le
    apply (logBlock_bounds _).2.trans
    gcongr
    exact_mod_cast (by unfold j;omega : 2*j≤k)
  next h => rw [show (k+1)/2=k/2 by omega,zero_mul,sub_self]

theorem sign_sum : Summable fun k => signGain k*logBlock k := by
  apply summable_of_sum_range_le (c:=1) (fun k => mul_nonneg
    (sign_gain_bound _).1 (logBlock_bounds _).1.le)
  intro n
  apply (sum_le_sum (s:=range n) (fun k _ => return_telescopes k)).trans
  rw [sum_range_sub' (fun k => evenReturn (k/2))]
  exact (sub_le_self _ (return_bounds _).1.le).trans (return_bounds _).2

end
end RoughParity
end
