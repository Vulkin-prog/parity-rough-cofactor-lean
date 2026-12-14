module

public import RoughParity.BasisData
public import RoughParity.Products

/-! # The four-form product -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace RoughParity
public section


variable {C H : ℝ} {X : ℕ}

theorem quartic_shape (hx : 0<X) :
    squareData (rows X) quartic root4 9 1 (9*X^2) 7 16 := by
  refine ⟨by decide,by positivity,?_,?_,?_⟩
  · intro i _ j _ he
    unfold root4 at he
    nlinarith
  · intro i hi
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hi
    have hi' := hx.trans hl
    unfold quartic root4
    have hh : i^2≤(2*X)^2 := Nat.pow_le_pow_left hu _
    exact ⟨by positivity,by nlinarith,by nlinarith [Nat.pow_le_pow_left hx 2],by ring⟩
  · intro i hi j hj
    have hu : j≤2*i := (mem_Ioc.mp hj).2.trans (Nat.mul_le_mul_left _ (mem_Ioc.mp hi).1.le)
    unfold quartic
    calc
      _ ≤ (2*i)*(2*(i+1))*((2*(3*i+1))*(2*(3*i+2))) :=
        Nat.mul_le_mul (Nat.mul_le_mul hu (by omega)) (Nat.mul_le_mul (by omega) (by omega))
      _ = _ := by ring

/-- Lemma 6.1 on all positive dyads, with explicit absolute constant 128
for the quartic. This also counts ordered pairs. -/
theorem quartic_collisions (hx : 0<X) (P : Finset ℕ) (Y : ℕ) :
    (collisions (rows X) (fun n => small P (quartic n)) (fun n => rough P (quartic n)) Y).card
    ≤ 128*Y^2 :=
  quadratic_bound (quartic_shape hx) (fun _ _ => (parts _ _).symm) Y

/-- Theorem 6.1, quartic case. Uniqueness against *all* rows in the dyad.
The constant is independent of X for each positive C and H. -/
theorem quartic_reconstruction (hc : 0<C) (hh : 0<H) :
    ∃ K : ℝ, ∀ᶠ X : ℕ in atTop,
      ((ambiguous X (four C X)).card:ℝ) ≤ K*X/(log X)^H := by
  let L := factorCost C H*8
  refine ⟨(128:ℝ)+((L+L)+(L+L)),?_⟩
  filter_upwards [eventual_admissible hc hh,eventually_gt_atTop 0] with X ha hx
  have h₀ : form X 8 (fun i => i) := ⟨fun _ _ _ _ he => he,
    fun i hi => by obtain ⟨_,_⟩ := mem_Ioc.mp hi;dsimp;omega⟩
  have h₁ : form X 8 (fun i => i+1) := by
    constructor
    · intro i _ j _ h;dsimp at h;omega
    · intro i hi;obtain ⟨_,_⟩ := mem_Ioc.mp hi;dsimp;omega
  have h₂ : form X 8 (fun i => 3*i+1) := by
    constructor
    · intro i _ j _ h;dsimp at h;omega
    · intro i hi;obtain ⟨_,_⟩ := mem_Ioc.mp hi;dsimp;omega
  have h₃ : form X 8 (fun i => 3*i+2) := by
    constructor
    · intro i _ j _ h;dsimp at h;omega
    · intro i hi;obtain ⟨_,_⟩ := mem_Ioc.mp hi;dsimp;omega
  rw [le_div_iff₀ (Real.rpow_pos_of_pos (show 0<log X by linarith [ha.2.2.1]) _)]
  have hb := four_projection ha h₀ h₁ h₂ h₃ (quartic_shape hx)
  norm_num [budget] at hb
  exact hb

end
end RoughParity
end
