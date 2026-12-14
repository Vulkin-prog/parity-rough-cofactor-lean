module

public import RoughParity.BasisData
public import RoughParity.Reflection

/-! # The observed pair and the two orientations of its ratio -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace RoughParity
public section


variable {N X n m s t Y : ℕ} {S T : ℕ → ℕ}

theorem reflected_rel (hn : n≤N) (hm : m≤N)
    (hf : reflected N n=S n*T n) (hg : reflected N m=S m*T m) (he : T n=T m) :
    rel (N^2) (S n) (S m) (radius N n) (radius N m) := by
  have hl := (reflection_id hn).2
  have hr := (reflection_id hm).2
  rw [hf,he] at hl
  rw [hg] at hr
  unfold rel
  linarith [congrArg (S m * ·) hl,congrArg (S n * ·) hr]

theorem reflected_data (hx : 0<X) (h₁ : 3*X≤N) (h₂ : N≤4*X)
    (hf : ∀ n ∈ rows X,reflected N n=S n*T n)
    {p : ℕ × ℕ} (hp : p∈reflectPairs X N S T Y) :
    0<S p.1 ∧ S p.1≤Y ∧ 0<S p.2 ∧ S p.2≤6*Y ∧ S p.1≠S p.2 ∧
      radius N p.1≤N ∧ radius N p.2≤N ∧
      rel (N^2) (S p.1) (S p.2) (radius N p.1) (radius N p.2) := by
  obtain ⟨hp,hneq⟩ := mem_filter.mp hp
  obtain ⟨hp,hy,hnm,he⟩ := mem_filter.mp hp
  obtain ⟨hn,hm⟩ := mem_product.mp hp
  obtain ⟨hn',ha,hl,_⟩ := reflected_range hx h₁ h₂ hn
  obtain ⟨hm',hb,_,hu⟩ := reflected_range hx h₁ h₂ hm
  have hc := (hf _ hn)
  have hd := (hf _ hm)
  have hg := reflected_rel hn' hm' hc hd he
  rw [hc] at ha hl
  rw [hd,←he] at hb hu
  refine ⟨Nat.pos_of_mul_pos_right ha,hy,Nat.pos_of_mul_pos_right hb,?_,?_,
    (reflection_id hn').1,(reflection_id hm').1,hg⟩
  · have he' := hu.trans (Nat.mul_le_mul_left 6 hl)
    rw [←mul_assoc] at he'
    exact (Nat.le_of_mul_le_mul_right he' (Nat.pos_of_mul_pos_left ha)).trans
      (Nat.mul_le_mul_left _ hy)
  intro h
  exact (reflection_equal hn' hm' (by rw [hc,hd,h,he])).elim hnm hneq

theorem norm_height (hx : 24≤X) (h : N≤4*X) (hs : s≤6*X) (ht : t≤6*X) :
    (normK N s t).divisors.card ≤ maxTau X := by
  have hk : normK N s t ≤ X^6 := by
    calc
      _ ≤ 6*X*(6*X)*(4*X)^2 := Nat.mul_le_mul
        (Nat.mul_le_mul ht ((Nat.sub_le s _).trans hs)) (Nat.pow_le_pow_left h 2)
      _ = 24^2*X^4 := by ring
      _ ≤ X^2*X^4 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hx _)
      _ = X^6 := by ring
  exact le_sup (f:=fun n : ℕ => n.divisors.card)
    (mem_range.mpr (Nat.lt_succ_of_le hk))

end
end RoughParity
end
