module

public import RoughParity.BasisData
public import RoughParity.ReflectedNorm
public import RoughParity.Projection

/-! # An exact reflection quotient on the dyad -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace RoughParity
public section


variable {N X n m : ℕ} {S T : ℕ → ℕ}

theorem radius_injective (he : radius N n=radius N m) (hs : side N n=side N m) : n=m := by
  unfold radius at he
  simp [side] at hs
  omega

theorem radius_pair {p q : ℕ × ℕ} (he : sides N p=sides N q)
    (h₁ : radius N p.1=radius N q.1) (h₂ : radius N p.2=radius N q.2) : p=q := by
  obtain ⟨ha,hb⟩ := Prod.mk.inj he
  exact Prod.ext (radius_injective h₁ ha) (radius_injective h₂ hb)

theorem reflection_id (hn : n≤N) :
    radius N n≤N ∧ (radius N n)^2+4*reflected N n=N^2 := by
  unfold radius reflected
  refine ⟨by omega,?_⟩
  rcases le_total (2*n) N with h|h
  · rw [Nat.sub_eq_zero_of_le h,zero_add]
    zify [h,hn]
    ring
  rw [Nat.sub_eq_zero_of_le h,add_zero]
  zify [h,hn]
  ring

theorem reflection_equal (hn : n≤N) (hm : m≤N)
    (h : reflected N n=reflected N m) : n=m ∨ n+m=N := by
  have h₁ := (reflection_id hn).2
  have h₂ := (reflection_id hm).2
  rw [h] at h₁
  have he : radius N n=radius N m := by nlinarith
  unfold radius at he
  omega

theorem reflected_range (hx : 0<X) (h₁ : 3*X≤N) (h₂ : N≤4*X) (hn : n∈rows X) :
    n≤N ∧ 0<reflected N n ∧ X^2≤reflected N n ∧ reflected N n≤6*X^2 := by
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hn
  have hlow : X^2≤reflected N n := by
    rw [sq];exact Nat.mul_le_mul hl.le (by omega : X≤N-n)
  exact ⟨by omega,(pow_pos hx _).trans_le hlow,hlow,
    (Nat.mul_le_mul hu (by omega : N-n≤3*X)).trans_eq (by ring)⟩

theorem reflected_form (h₁ : 3*X≤N) (h₂ : N≤4*X) : form X 3 (fun n => N-n) := by
  constructor
  · intro i hi j hj he
    obtain ⟨_,_⟩ := mem_Ioc.mp hi
    obtain ⟨_,_⟩ := mem_Ioc.mp hj
    dsimp at he
    omega
  intro i hi
  obtain ⟨_,_⟩ := mem_Ioc.mp hi
  dsimp
  omega

end
end RoughParity
end
