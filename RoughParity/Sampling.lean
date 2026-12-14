module

public import RoughParity.BasisData
public import RoughParity.Necessary
public import RoughParity.Quartic

/-! # Changing a target at a fixed sampling law -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace RoughParity
public section


open MeasureTheory
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

/-- Both transfer inequalities of §8, pointwise in the chosen predictor.
Any extra draws can be included in the probability space. -/
theorem transfer (U D d : Ω → ℝ) (hu : ∀ i, |U i|≤1) (hd : ∀ i, |D i|≤1)
    (ht : ∀ i, |d i|≤1) (hs : MeasurableSet {i | D i≠d i})
    (ha : Integrable (fun i => U i*D i) μ) (hb : Integrable (fun i => U i*d i) μ) :
    |∫ i,U i*D i ∂μ| ≤ |∫ i,U i*d i ∂μ|+2*μ.real {i | D i≠d i} := by
  let E := {i | D i≠d i}
  let R := fun i => U i*D i-U i*d i
  have hl : (fun i => ‖R i‖) ≤ E.indicator (fun _ => (2:ℝ)) := by
    intro i
    change ‖R i‖ ≤ _
    by_cases h : i∈E
    · rw [Set.indicator_of_mem h,Real.norm_eq_abs]
      dsimp only [R]
      apply (abs_sub _ _).trans
      rw [abs_mul,abs_mul]
      linarith [mul_le_mul (hu i) (hd i) (abs_nonneg _) zero_le_one,
        mul_le_mul (hu i) (ht i) (abs_nonneg _) zero_le_one]
    have he : D i=d i := not_ne_iff.mp h
    rw [Set.indicator_of_notMem h]
    simp [R,he]
  have he := (norm_integral_le_integral_norm R).trans
    (integral_mono (ha.sub hb).norm ((integrable_const 2).indicator hs) hl)
  rw [integral_indicator_const _ hs,smul_eq_mul,Real.norm_eq_abs] at he
  have he' : ∫ i,R i ∂μ=(∫ i,U i*D i ∂μ)-(∫ i,U i*d i ∂μ) := integral_sub ha hb
  rw [he'] at he
  linarith [abs_sub_abs_le_abs_sub (∫ i,U i*D i ∂μ) (∫ i,U i*d i ∂μ)]

theorem draw_law {n : ℕ} (hn : 1<n) :
    (∀ p,0≤draw n p) ∧ ∑ p ∈ n.primeFactors,draw n p=1 := by
  refine ⟨fun p => div_nonneg (mul_nonneg (Nat.cast_nonneg _) (log_natCast_nonneg p))
    (log_natCast_nonneg n),?_⟩
  unfold draw
  rw [←sum_div,←log_identity (by omega : 0<n),div_self (log_pos (by exact_mod_cast hn)).ne']

theorem sign_product (P : Finset ℕ) (n : ℕ) :
    Lsign (quartic n) = Lsign (small P (quartic n))*Lsign (rough P (quartic n)) := by
  have h := ArithmeticFunction.liouville_apply_mul (small P (quartic n)) (rough P (quartic n))
  rw [parts] at h
  unfold Lsign
  exact_mod_cast h

end
end RoughParity
end
