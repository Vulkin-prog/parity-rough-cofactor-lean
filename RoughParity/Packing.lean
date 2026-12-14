module

public import RoughParity.BasisData
public import RoughParity.Square

/-! # Encoding a collision by a factor pair and a single bin -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace RoughParity
public section


variable {x y z w s t e R A B : ℕ}

theorem rel_flip (h : rel e s t x y) : rel e t s y x := Eq.symm h

theorem rel_y (hs : 0<s) (h₁ : rel e s t x y) (h₂ : rel e s t x w) : y=w := by
  have hx := Nat.eq_of_mul_eq_mul_left hs (Nat.add_right_cancel (Eq.trans h₁ (Eq.symm h₂)))
  nlinarith

theorem separated_nat (hr : 0<R) (he : 0<e) (ht : 0<t) (hn : t<s) (hx : R≤x)
    (hy : R≤y) (hz : R≤z) (hw : R≤w) (h₁ : rel e s t x y) (h₂ : rel e s t z w)
    (hi : e*x/R=e*z/R) : x=z := by
  by_contra h
  have hg := separated (x:=x) (y:=y) (z:=z) (w:=w) (s:=s) (t:=t) (e:=e) (R:=R)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by unfold rel at h₁; exact_mod_cast h₁) (by unfold rel at h₂;exact_mod_cast h₂) (by omega)
  have h₃ := Nat.lt_mul_div_succ (e*x) hr
  have h₄ := Nat.lt_mul_div_succ (e*z) hr
  have h₅ := Nat.mul_div_le (e*x) R
  have h₆ := Nat.mul_div_le (e*z) R
  rw [hi,mul_add,mul_one] at h₃
  rw [hi] at h₅
  rw [mul_add,mul_one] at h₄
  have ht' : (R:ℤ)< |((e*x:ℕ):ℤ)-((e*z:ℕ):ℤ)| := by
    rw [Nat.cast_mul,Nat.cast_mul,←mul_sub,abs_mul,abs_of_pos (by omega : 0<(e:ℤ))]
    exact hg
  rw [lt_abs] at ht'
  omega

theorem bucket_unique (hr : 0<R) (he : 0<e) (hs : 0<s) (ht : 0<t) (hn : s≠t)
    (hx : R≤x) (hy : R≤y) (hz : R≤z) (hw : R≤w)
    (h₁ : rel e s t x y) (h₂ : rel e s t z w)
    (hi : bucket e R s t x y=bucket e R s t z w) : x=z ∧ y=w := by
  unfold bucket at hi
  split at hi
  next h =>
    have hv := separated_nat hr he ht h hx hy hz hw h₁ h₂ hi
    subst z
    exact ⟨rfl,rel_y hs h₁ h₂⟩
  next h =>
    have hv := separated_nat hr he hs (by omega) hy hx hw hz (rel_flip h₁) (rel_flip h₂) hi
    subst w
    exact ⟨rel_y ht (rel_flip h₁) (rel_flip h₂),rfl⟩

theorem bucket_le (hr : 0<R) (hx : x≤A*R) (hy : y≤A*R) (e s t : ℕ) :
    bucket e R s t x y ≤ e*A := by
  have hd (u : ℕ) (hu : u≤A*R) : e*u/R ≤ e*A := by
    simpa only [←mul_assoc,Nat.mul_div_cancel _ hr] using
      Nat.div_le_div_right (Nat.mul_le_mul_left e hu) (c:=R)
  unfold bucket
  split
  · exact hd _ hx
  exact hd _ hy

end
end RoughParity
end
