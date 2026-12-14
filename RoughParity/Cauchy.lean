module

public import RoughParity.BasisData
public import RoughParity.Pairs

/-! # A bilinear error estimate with the two marginal energies explicit -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace RoughParity
public section


variable {q c : ℕ} {A B : Finset ℕ}

theorem finite_cs {α : Type} (F : Finset α) (x y : α → ℝ) {V W : ℝ}
    (hv : ∑ i ∈ F,x i^2 ≤ V) (hw : ∑ i ∈ F,y i^2 ≤ W) :
    ∑ i ∈ F,x i*y i ≤ √V*√W := by
  have hv' : 0≤V := (sum_nonneg fun _ _ => sq_nonneg _).trans hv
  have hw' : 0≤W := (sum_nonneg fun _ _ => sq_nonneg _).trans hw
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_sqrt hv',sq_sqrt hw']
  exact (sum_mul_sq_le_sq_mul_sq F x y).trans
    (mul_le_mul hv hw (sum_nonneg fun _ _ => sq_nonneg _) hv')

theorem mean_energy (A : Finset ℕ) (hq : 0<q) (hc : c.Coprime q) :
    (∑ _p ∈ curve q c,(A.card/(q:ℝ))^2) ≤ baseline A q := by
  rw [sum_const,nsmul_eq_mul,curve_size hq hc]
  apply (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.totient_le q))
    (sq_nonneg (A.card/(q:ℝ)))).trans
  unfold baseline
  apply le_of_eq
  field_simp

theorem product_error (A B : Finset ℕ) (hq : 0<q) (hc : c.Coprime q) :
    |(hits A B q c:ℝ)-expected A B q| ≤
      √(variance A q)*√(variance B q)+√(variance A q)*√(baseline B q)+
        √(baseline A q)*√(variance B q) := by
  let F := curve q c
  let u (p : ℕ × ℕ) := errorAt A q p.1
  let v (p : ℕ × ℕ) := errorAt B q p.2
  let a := (A.card:ℝ)/q
  let b := (B.card:ℝ)/q
  have hu : ∑ p ∈ F,u p^2 ≤ variance A q :=
    projected_error A (first_inj hc) (fun _ h => (curve_spec hc h).1)
  have hv : ∑ p ∈ F,v p^2 ≤ variance B q :=
    projected_error B (second_inj hc) (fun _ h => (curve_spec hc h).2.1)
  apply le_trans _ (add_le_add (add_le_add (finite_cs F u v hu hv)
    (finite_cs F u (fun _ => b) hu (mean_energy B hq hc)))
    (finite_cs F (fun _ => a) v (mean_energy A hq hc) hv))
  have hm : expected A B q = ∑ _p ∈ F,a*b := by
    rw [sum_const,nsmul_eq_mul,curve_size hq hc];rfl
  rw [hits_formula A B hq,hm,←sum_sub_distrib,←sum_add_distrib,←sum_add_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro p _
  let x := hist A q p.1
  let y := hist B q p.2
  change |x*y-a*b|≤|x-a| * |y-b|+|x-a| *b+a*|y-b|
  rw [show x*y-a*b=(x-a)*(y-b)+(x-a)*b+a*(y-b) by ring]
  apply (abs_add_le _ _).trans
  apply add_le_add
  · apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg (by unfold b;positivity : 0≤b)]
  rw [abs_mul,abs_of_nonneg (by unfold a;positivity : 0≤a)]

end
end RoughParity
end
