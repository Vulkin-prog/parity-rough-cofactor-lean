module

public import RoughParity.AdmissibleMarks
public import RoughParity.Bilinear

/-! # Combining a global first moment with bounded marking multiplicity -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace RoughParity
@[expose] public section


variable {α : Type} {L κ t z : ℝ} {X R : ℕ} {F : Finset α}
  {n a b f g : α → ℕ}

/-- Finite density transfer. No assumption of independence of the two
excess factors is used. Every acceptable row is tested on the full dyad. -/
theorem extract_rows (hz : 1<z) (hx : 0<X) (hL : exponent z X=L)
    (hk : 0<κ) (ht : 0<t) (he : L=6*κ+14+100*t)
    (hm : ∀ i ∈ F,marked X z L κ t (n i) (a i) (b i) (f i) (g i))
    (hmul : ∀ m,(F.filter fun i => n i=m).card≤R)
    (hav : ∑ i ∈ F,(exponent z (f i)+exponent z (g i)) ≤ (2+t/2)*F.card) :
    t/2*F.card ≤ (2+t)*((accepted X z (z^(L-(κ+t)))).card:ℝ)*R := by
  let w i := exponent z (f i)+exponent z (g i)
  let G := F.filter fun i => w i≤2+t
  let E := accepted X z (z^(L-(κ+t)))
  have hp (i) : 0≤w i :=
    add_nonneg (div_nonneg (log_natCast_nonneg _) (log_pos hz).le)
      (div_nonneg (log_natCast_nonneg _) (log_pos hz).le)
  have hg : G.card≤E.card*R := by
    apply count_fibres (T:=E) n _ le_rfl
    · intro m _ V hv
      apply le_trans _ (hmul m)
      exact card_le_card fun i h => mem_filter.mpr
        ⟨(mem_filter.mp (hv i h).1).1,(hv i h).2⟩
    intro i h
    obtain ⟨h₁,h₂⟩ := mem_filter.mp h
    exact marked_accepted hz hx hL hk ht he (hm i h₁) h₂
  have hc : (2+t)*(F.card:ℝ) ≤ ∑ i ∈ F,(w i+if w i≤2+t then 2+t else 0) := by
    rw [mul_comm,←nsmul_eq_mul,←sum_const]
    apply sum_le_sum
    intro i _
    split <;> linarith [hp i]
  rw [sum_add_distrib,←sum_filter,sum_const,nsmul_eq_mul] at hc
  change _ ≤ (∑ i ∈ F,w i)+(G.card:ℝ)*(2+t) at hc
  have hh := mul_le_mul_of_nonneg_left
    (by exact_mod_cast hg : (G.card:ℝ)≤E.card*(R:ℝ)) (by positivity : (0:ℝ)≤2+t)
  change t/2*F.card ≤ (2+t)*(E.card:ℝ)*R
  change ∑ i ∈ F,w i ≤ _ at hav
  linarith

end
end RoughParity
end
