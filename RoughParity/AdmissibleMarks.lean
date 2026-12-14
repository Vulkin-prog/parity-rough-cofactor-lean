module

public import RoughParity.BasisData
public import RoughParity.Margins

/-! # From certified factorizations to accepted rows -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace RoughParity
public section


variable {L κ t z : ℝ} {X n a b f g : ℕ}

theorem exponent_mul (ha : 0<a) (hb : 0<b) (z : ℝ) :
    exponent z (a*b)=exponent z a+exponent z b := by
  rw [exponent,exponent,exponent,Nat.cast_mul,log_mul (by positivity) (by positivity),add_div]

theorem from_pair_log (hz : 1<z) (ha : 0<a) (hb : 0<b)
    (h : exponent z a+exponent z b≤L) : shortPair (z^L) (a,b) := by
  rw [←exponent_mul ha hb,exponent,div_le_iff₀ (log_pos hz)] at h
  refine ⟨ha,hb,?_⟩
  have hz' : 0<z := by linarith
  change a*(b:ℝ)≤z^L
  rw [←Nat.cast_mul,←log_le_log_iff (by positivity) (by positivity),log_rpow hz']
  exact h

theorem marked_accepted (hz : 1<z) (hx : 0<X) (hL : exponent z X=L)
    (hk : 0<κ) (ht : 0<t) (he : L=6*κ+14+100*t)
    (hm : marked X z L κ t n a b f g) (hc : exponent z f + exponent z g ≤ 2+t) :
    n∈accepted X z (z^(L-(κ+t))) := by
  obtain ⟨hn,ha,hb,hf,hg,h₂,h₃,hp,hu,hu',ha₀,ha₁,hb₀,hb₁⟩ := hm
  have h₁ : 0<(readers z n).1 := small_pos ⌊z⌋₊.primesLE _
  obtain ⟨hl,h₄,h₅,h₆⟩ := mark_exponents (f:=exponent z f) (g:=exponent z g) hk ht he hu hu' ha₀ ha₁ hb₀ hb₁
    (div_nonneg (log_natCast_nonneg _) (log_pos hz).le)
    (div_nonneg (log_natCast_nonneg _) (log_pos hz).le) hc
  rw [←exponent_mul h₁ ha z,←exponent_mul (Nat.mul_pos h₁ ha) hb z] at hl
  have hbi : X<(readers z n).1*a*b := by
    rw [←hL,exponent,exponent,div_lt_div_iff_of_pos_right (log_pos hz),
      log_lt_log_iff (by positivity) (by positivity)] at hl
    exact_mod_cast hl
  rw [←exponent_mul ha hf,←h₂] at h₄ h₆
  rw [←exponent_mul hb hg,←h₃] at h₅ h₆
  have hp₂ : 0<(readers z n).2.1 := by rw [h₂];positivity
  have hp₃ : 0<(readers z n).2.2 := by rw [h₃];positivity
  have h₇ := from_pair_log hz h₁ hp₂ h₄
  have h₈ := from_pair_log hz h₁ hp₃ h₅
  have h₉ := from_pair_log hz hp₂ hp₃ h₆
  have hx' : z^(L-(κ+t))<(X:ℝ) := by
    have hh := log_pos hz
    have hzp : 0<z := by linarith
    rw [←log_lt_log_iff (by positivity) (by positivity),log_rpow hzp]
    rw [exponent,div_eq_iff hh.ne'] at hL
    nlinarith
  exact mem_filter.mpr ⟨hn,automatic_incomplete hn hx' h₇ h₈,hbi.le.trans hp,h₇,h₈,h₉⟩

end
end RoughParity
end
