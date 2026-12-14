module

public import RoughParity.BasisData
public import RoughParity.Majorant

/-! # Choice of tilt for every logarithmic saving -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace RoughParity
public section


variable {C H : ℝ} {X : ℕ}

theorem eventual_admissible (hc : 0<C) (hh : 0<H) :
    ∀ᶠ X : ℕ in atTop,admissible C H X := by
  have hg : Tendsto (fun X : ℕ => log X) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hg.eventually (eventually_gt_atTop 1),
    hg.eventually (isLittleO_log_id_atTop.bound (by positivity : 0<1/(32*H)))]
    with X hx hm
  have h₀ : 0<log X := by linarith
  simp only [id_eq,Real.norm_eq_abs,abs_of_pos (log_pos hx),abs_of_pos h₀] at hm
  refine ⟨hc,hh,hx,?_⟩
  rw [gammaX,div_le_iff₀ h₀]
  field_simp at hm
  linarith

theorem gamma_data (ha : admissible C H X) :
    1 ≤ cutoff C X ∧ 0 ≤ gammaX H X ∧ gammaX H X*log (cutoff C X)=16*H/C ∧
    gammaX H X*(log X/16)=H*log (log X) := by
  obtain ⟨hc,hh,hx,_⟩ := ha
  have h₀ : 0<log X := by linarith
  have h₁ := log_pos hx
  unfold gammaX cutoff
  rw [log_exp]
  exact ⟨one_le_exp_iff.mpr (by positivity),by positivity,by field_simp,by field_simp⟩

theorem admissible_moment (ha : admissible C H X) (N : ℕ) :
    moment (erased C X) (gammaX H X) N ≤ factorCost C H*N := by
  obtain ⟨hy,hγ,he,_⟩ := gamma_data ha
  exact uniform_moment hy hγ ha.2.2.2 he.le N

end
end RoughParity
end
