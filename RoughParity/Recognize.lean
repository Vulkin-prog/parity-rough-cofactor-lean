module

public import RoughParity.BasisData
public import RoughParity.Few

/-! # Recognition and power-saving pair ambiguity -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace RoughParity
public section


variable {X : ℕ} {z B u v : ℝ} {F : Finset ℕ}

/-- Membership is a function of the observation, even when tested
against the entire dyad. -/
theorem recognizable (X : ℕ) (z B : ℝ) :
    ∃ R : Finset (ℕ × ℕ × ℕ), ∀ n ∈ rows X, n∈accepted X z B ↔ readers z n∈R := by
  refine ⟨(accepted X z B).image (readers z),fun n hn => ⟨mem_image_of_mem _,?_⟩⟩
  intro h
  obtain ⟨m,hm,he⟩ := mem_image.mp h
  obtain ⟨hr,hq⟩ := mem_filter.mp hm
  exact (exact_triple hr hn hq.2.1 he) ▸ hm

theorem bad_bound (hb : 0≤B) (hx : B≤X) {W : ℝ} (hw : 0≤W)
    (hf : F ⊆ accepted X z B) :
    ((badPairs F z W).card:ℝ) ≤ 3*(B*maxTau X*W) := by
  have h (n) (hn : n∈F) := (mem_filter.mp (hf hn)).2.2.2
  have ht : (badPairs F z W).card ≤ (few F (pair12 z) W).card+
      (few F (pair13 z) W).card+(few F (pair23 z) W).card :=
    (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
  have he := (Nat.cast_le (α:=ℝ)).mpr ht
  push_cast at he
  linarith [few_bound (F:=F) hb hx hw (f:=pair12 z) (fun n hn => (h n hn).1),
    few_bound (F:=F) hb hx hw (f:=pair13 z) (fun n hn => (h n hn).2.1),
    few_bound (F:=F) hb hx hw (f:=pair23 z) (fun n hn => (h n hn).2.2)]

/-- For any subset satisfying the product caps and period criterion,
the three exceptional pair sets together have size at most
3 X^(1-(v-u)/2). The population need not be random or typical. -/
theorem pair_ambiguity (hu : 0<u) (hv : u<v) :
    ∀ᶠ X : ℕ in atTop, ∀ z : ℝ,∀ F ⊆ accepted X z ((X:ℝ)^(1-v)),
      ((badPairs F z ((X:ℝ)^u)).card:ℝ) ≤ 3*(X:ℝ)^(1-(v-u)/2) := by
  filter_upwards [eventually_gt_atTop 0,tau_bound (by linarith : 0<(v-u)/2)] with X hx ht
  intro z F hf
  have hx' : (1:ℝ)≤X := by exact_mod_cast hx
  have hx'' : (0:ℝ)<X := by positivity
  have hb := (Real.rpow_le_rpow_of_exponent_le hx' (show 1-v≤1 by linarith)).trans_eq
    (Real.rpow_one _)
  apply (bad_bound (by positivity) hb (by positivity : 0≤(X:ℝ)^u) hf).trans
  rw [show 1-(v-u)/2=1-v+(v-u)/2+u by ring,Real.rpow_add hx'',Real.rpow_add hx'']
  gcongr

end
end RoughParity
end
