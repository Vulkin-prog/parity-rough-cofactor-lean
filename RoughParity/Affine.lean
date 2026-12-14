module

public import RoughParity.BasisData
public import RoughParity.Products

/-! # Signed intercepts and the range of the affine square root -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace RoughParity
public section


variable {X a c i j K : ℕ} {b d : ℤ}

theorem affine_data (ha : 0<a) (_hx : 0<X) (hb : 2*b.natAbs≤X) (hi : i∈rows X) :
    (aff a b i:ℤ)=a*(i:ℤ)+b ∧ 0<aff a b i ∧
    a*X≤2*aff a b i ∧ 2*aff a b i≤5*(a*X) := by
  obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hi
  have hl : X ≤ a*X := Nat.le_mul_of_pos_left _ ha
  have h₃ := Nat.mul_le_mul_left a h₁.le
  have h₄ := Nat.mul_le_mul_left a h₂
  rw [←mul_assoc,mul_comm a 2,mul_assoc] at h₄
  have hp : (0:ℤ)<(a:ℤ)*i+b := by omega
  have he : (aff a b i:ℤ)=a*(i:ℤ)+b := Int.toNat_of_nonneg hp.le
  exact ⟨he,by omega,by omega,by omega⟩

theorem affine_form (ha : 0<a) (hx : 0<X) (hb : 2*b.natAbs≤X) (hk : 3*a≤K) :
    form X K (aff a b) := by
  constructor
  · intro i hi j hj he
    have hi' := (affine_data ha hx hb hi).1
    rw [he,(affine_data ha hx hb hj).1] at hi'
    exact_mod_cast mul_left_cancel₀ (by positivity : (a:ℤ)≠0) (add_right_cancel hi'.symm)
  · intro i hi
    obtain ⟨_,hh,_,hu⟩ := affine_data ha hx hb hi
    have ht := Nat.mul_le_mul_right X hk
    rw [mul_assoc] at ht
    exact ⟨hh,by omega⟩

theorem affine_square (ha : 0<a) (hc : 0<c) (hx : 0<X)
    (hb : 2*b.natAbs≤X) (hd : 2*d.natAbs≤X) (hi : i∈rows X) :
    (root2 a b c d i)^2=4*a*c*(aff a b i*aff c d i)+detSq a b c d := by
  apply (Nat.cast_injective (R:=ℤ))
  unfold root2 detSq
  push_cast
  rw [(affine_data ha hx hb hi).1,(affine_data hc hx hd hi).1,sq_abs]
  ring

end
end RoughParity
end
