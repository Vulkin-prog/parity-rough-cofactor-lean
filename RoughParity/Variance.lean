module

public import RoughParity.BasisData
public import RoughParity.Parseval

/-! # A large sieve for the full residue histograms of arbitrary sets -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace RoughParity
public section


variable {A M : Finset ℕ} {h Q N q : ℕ}

theorem variance_eq (A : Finset ℕ) (hq : 0<q) :
    variance A q = (∑ r ∈ range q,hist A q r^2)-A.card^2/(q:ℝ) := by
  have : (q:ℝ)≠0 := by positivity
  unfold variance
  simp only [sub_sq,sum_add_distrib,sum_sub_distrib,←sum_mul,←mul_sum,
    hist_mass A hq,sum_const,card_range,nsmul_eq_mul]
  field_simp
  ring

theorem variance_fourier (ha : A⊆range N) (hq : 0<q) :
    variance A q = (∑ x ∈ frequencies q,energy N (flag A) x)/q := by
  have hi : Set.InjOn (fun r : ℕ => (r:ℚ)/q) (↑(Ico 1 q)) :=
    fun _ _ _ _ h => Nat.cast_injective ((div_left_inj₀ (by positivity : (q:ℚ)≠0)).mp h)
  have he : energy N (flag A) 0=(A.card:ℝ)^2 := by
    rw [energy,flag_sum ha]
    simp [character,wave]
  rw [frequencies,sum_image hi,sum_Ico_eq_sub _ (show 1≤q from hq),parseval ha hq,
    sum_range_one,Nat.cast_zero,zero_div,he,variance_eq A hq,sub_div,
    mul_div_cancel_left₀ _ (by positivity : (q:ℝ)≠0)]

/-- Aggregate residue variance with the gain from the smallest prime.
For Q strictly below N by a fixed power and h a positive power, this is
o(N^2) with a power saving. -/
theorem residue_variance (hh : 0<h) (hm : moduli M h Q) (ha : A⊆range N) :
    (∑ q ∈ M,variance A q) ≤ varianceCost h Q N*A.card := by
  rw [sum_congr rfl (fun q hq => variance_fourier ha (hm q hq).1)]
  apply (average_energy hh hm N (flag A)).trans_eq
  have he : ∑ n ∈ range N,‖flag A n‖^2=(A.card:ℝ) := by
    simp only [flag,apply_ite norm,norm_one,norm_zero,ite_pow,one_pow,zero_pow
      (by decide : 2≠0),sum_boole,filter_mem_eq_inter,inter_eq_right.mpr ha]
  rw [he]

end
end RoughParity
end
