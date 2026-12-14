module

public import RoughParity.BasisData
public import RoughParity.Recognize
public import RoughParity.Supply

/-! # Parameter selection for the larger range of incomplete observations -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace RoughParity
public section


variable {L κ t θ z : ℝ} {X n : ℕ}

/-- Both marginals are strictly longer than every modulus, including
one extra prime up to z. -/
theorem margins (hk : 0<κ) (ht : 0<t) (he : L=6*κ+14+100*t) :
    let b := sitePower κ t
    let P := primePower κ t
    let R := splitPower L κ t
    1<P-t/4 ∧ P+t/4<2*(b-t/4) ∧ 1+2*(b+t/4)<R-t/2 ∧
    b+t/4+(2+t)+(κ+t)<P-t/2 ∧ 2*(b+t/4)+(2+t)+(κ+t)<L ∧
    0<(κ+t)/L ∧ (κ+t)/L<1 := by
  have hl : 0<L := by linarith
  dsimp [splitPower,primePower,sitePower]
  refine ⟨by linarith,by linarith,by linarith,by linarith,by linarith,
    by positivity,(div_lt_iff₀ hl).mpr (by linarith)⟩

/-- Any θ in (0,1/14) and any κ strictly between 0 and (1/θ-14)/6
allow this parameter choice. -/
theorem choose_slack (ht : 0<θ) (hk : 0<κ) (hh : κ<(1/θ-14)/6) :
    θ<1/14 ∧ ∃ t : ℝ,0<t ∧ 1/θ=6*κ+14+100*t := by
  have hi : 14<1/θ := by linarith
  rw [lt_div_iff₀ ht] at hi
  exact ⟨by linarith,⟨(1/θ-6*κ-14)/100,by linarith,by ring⟩⟩

/-- Numeric implications of the marked construction, with logarithms
expressed in units of log z. -/
theorem mark_exponents (hk : 0<κ) (ht : 0<t) (he : L=6*κ+14+100*t)
    {u a b f g : ℝ}
    (hu : L-primePower κ t-t/2≤u) (hu' : u≤L-primePower κ t+t/2)
    (ha : sitePower κ t-t/4≤a) (ha' : a≤sitePower κ t+t/4)
    (hb : sitePower κ t-t/4≤b) (hb' : b≤sitePower κ t+t/4)
    (hf : 0≤f) (hg : 0≤g) (hfg : f+g≤2+t) :
    L<u+a+b ∧ u+(a+f)≤L-(κ+t) ∧ u+(b+g)≤L-(κ+t) ∧
      a+f+(b+g)≤L-(κ+t) := by
  unfold primePower at hu hu'
  unfold sitePower at *
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

/-- Meeting the three product caps strictly below X already ensures
incompleteness. The two extra large prime marks can be omitted. -/
theorem automatic_incomplete {B : ℝ} (hn : n∈rows X) (hz : B<X)
    (ha : shortPair B (pair12 z n)) (hb : shortPair B (pair13 z n)) :
    incomplete z n := by
  unfold pair12 at ha
  unfold pair13 at hb
  obtain ⟨hx,_⟩ := mem_Ioc.mp hn
  have hl {a b : ℕ} (h : shortPair B (a,b)) : a<X ∧ b<X := by
    obtain ⟨h₁,h₂,h₃⟩ := h
    have hh : a*b<X := by exact_mod_cast h₃.trans_lt hz
    exact ⟨(Nat.le_mul_of_pos_right _ h₂).trans_lt hh,(Nat.le_mul_of_pos_left _ h₁).trans_lt hh⟩
  have h := hl ha
  have h' := hl hb
  unfold incomplete
  omega

end
end RoughParity
end
