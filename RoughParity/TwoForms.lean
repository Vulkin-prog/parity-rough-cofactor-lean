module

public import RoughParity.BasisData
public import RoughParity.Affine

/-! # Every nondegenerate pair of increasing affine forms -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace RoughParity
public section


variable {X a c : ℕ} {b d : ℤ} {C H : ℝ}

theorem affine_shape (ha : 0<a) (hc : 0<c) (hne : (a:ℤ)*d-b*c≠0)
    (hx : 0<X) (hb : 2*b.natAbs≤X) (hd : 2*d.natAbs≤X) :
    squareData (rows X) (fun i => aff a b i*aff c d i)
      (root2 a b c d) (4*a*c) (detSq a b c d) (a*c*X) 5 25 := by
  refine ⟨pow_pos (Int.natAbs_pos.mpr hne) _,by positivity,?_,?_,?_⟩
  · intro i hi j hj he
    have h := congrArg (Nat.cast (R:=ℤ)) he
    unfold root2 at h
    push_cast at h
    rw [(affine_data ha hx hb hi).1,(affine_data hc hx hd hi).1,
      (affine_data ha hx hb hj).1,(affine_data hc hx hd hj).1] at h
    have ht : (2*a*c:ℤ)*i=(2*a*c:ℤ)*j := by linarith
    exact_mod_cast mul_left_cancel₀ (by positivity : (2*a*c:ℤ)≠0) ht
  · intro i hi
    obtain ⟨_,h₀,h₁,h₂⟩ := affine_data ha hx hb hi
    obtain ⟨_,h₃,h₄,h₅⟩ := affine_data hc hx hd hi
    refine ⟨Nat.mul_pos h₀ h₃,?_,?_,affine_square ha hc hx hb hd hi⟩
    · unfold root2
      linarith [Nat.mul_le_mul_left c h₁,Nat.mul_le_mul_left a h₄]
    · unfold root2
      linarith [Nat.mul_le_mul_left c h₂,Nat.mul_le_mul_left a h₅]
  · intro i hi j hj
    have h₁ := (affine_data ha hx hb hi).2.2.1
    have h₂ := (affine_data ha hx hb hj).2.2.2
    have h₃ := (affine_data hc hx hd hi).2.2.1
    have h₄ := (affine_data hc hx hd hj).2.2.2
    exact (Nat.mul_le_mul (by omega : aff a b j≤5*aff a b i)
        (by omega : aff c d j≤5*aff c d i)).trans_eq (by ring)

/-- Lemma 6.1 for arbitrary integer intercepts. The constant depends
only on the determinant, once the specified dyad conditions hold. -/
theorem affine_collisions (ha : 0<a) (hc : 0<c) (hne : (a:ℤ)*d-b*c≠0)
    (hx : 0<X) (hb : 2*b.natAbs≤X) (hd : 2*d.natAbs≤X) (P : Finset ℕ) (Y : ℕ) :
    (collisions (rows X) (fun n => small P (aff a b n*aff c d n))
      (fun n => rough P (aff a b n*aff c d n)) Y).card ≤ 25*(detSq a b c d*5+1)*Y^2 :=
  quadratic_bound (affine_shape ha hc hne hx hb hd) (fun _ _ => (parts _ _).symm) Y

/-- Theorem 6.1, arbitrary pair of affine forms. Neither the cofactor of
the second row nor the assignment of primes to sites is given. -/
theorem affine_reconstruction (ha : 0<a) (hc : 0<c) (hne : (a:ℤ)*d-b*c≠0)
    (hC : 0<C) (hh : 0<H) :
    ∃ K : ℝ, ∀ᶠ X : ℕ in atTop,
      ((ambiguous X (two a b c d C X)).card:ℝ) ≤ K*X/(log X)^H := by
  let K := 3*(a+c)
  refine ⟨((25*(detSq a b c d*5+1):ℕ):ℝ)+(factorCost C H*K+factorCost C H*K),?_⟩
  filter_upwards [eventual_admissible hC hh,eventually_gt_atTop 0,
    eventually_ge_atTop (2*b.natAbs),eventually_ge_atTop (2*d.natAbs)] with X hX hx hb hd
  rw [le_div_iff₀ (Real.rpow_pos_of_pos (show 0<log X by linarith [hX.2.2.1]) _)]
  exact two_projection hX (affine_form ha hx hb (by unfold K;omega : 3*a≤K))
    (affine_form hc hx hd (by unfold K;omega)) (affine_shape ha hc hne hx hb hd)

end
end RoughParity
end
