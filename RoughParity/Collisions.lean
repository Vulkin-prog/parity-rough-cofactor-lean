module

public import RoughParity.BasisData
public import RoughParity.Packing

/-! # Quadratic collision bound for the unlabelled product -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace RoughParity
public section


variable {F : Finset ℕ} {P U S T : ℕ → ℕ} {k e R A B Y i j : ℕ}

theorem collision_data (hd : squareData F P U k e R A B) (hf : ∀ i ∈ F,P i=S i*T i)
    {p : ℕ × ℕ} (hp : p ∈ collisions F S T Y) :
    p.1 ∈ F ∧ p.2 ∈ F ∧ 0<S p.1 ∧ S p.1≤Y ∧ 0<S p.2 ∧ S p.2≤B*Y ∧ S p.1≠S p.2 ∧
      rel e (S p.1) (S p.2) (U p.1) (U p.2) := by
  obtain ⟨_,_,hi,hp',hb⟩ := hd
  obtain ⟨hm,hy,hn,ht⟩ := mem_filter.mp hp
  obtain ⟨h₁,h₂⟩ := mem_product.mp hm
  obtain ⟨hx,_,_,h₃⟩ := hp' _ h₁
  obtain ⟨hz,_,_,h₄⟩ := hp' _ h₂
  have hx' := hf _ h₁
  have hz' := hf _ h₂
  rw [hx'] at hx
  rw [hz'] at hz
  have hs := Nat.pos_of_mul_pos_right hx
  have hu := Nat.pos_of_mul_pos_left hx
  refine ⟨h₁,h₂,hs,hy,Nat.pos_of_mul_pos_right hz,?_,?_,?_⟩
  · have hv := hb _ h₁ _ h₂
    rw [hz',hx',←ht,←mul_assoc] at hv
    exact (Nat.le_of_mul_le_mul_right hv hu).trans (Nat.mul_le_mul_left _ hy)
  · intro he
    have hg : P p.1=P p.2 := by rw [hx',hz',he,ht]
    have heq : U p.1^2=U p.2^2 := by rw [h₃,h₄,hg]
    exact hn (hi h₁ h₂ (by nlinarith))
  · rw [rel,h₃,h₄,hx',hz',ht]
    ring

theorem code_unique (hd : squareData F P U k e R A B) (hf : ∀ i ∈ F,P i=S i*T i)
    (Y : ℕ) : Set.InjOn (code U S e R) (↑(collisions F S T Y)) := by
  intro p hp q hq he
  obtain ⟨h₁,h₂,hs,_,ht,_,hn,h⟩ := collision_data hd hf hp
  obtain ⟨h₃,h₄,_,_,_,_,_,h'⟩ := collision_data hd hf hq
  simp only [code,Prod.mk.injEq] at he
  obtain ⟨ha,hb,hc⟩ := he
  rw [←ha,←hb] at h' hc
  obtain ⟨he',hr,hi,hm,_⟩ := hd
  have hr' (n) (hh : n ∈ F) := (hm n hh).2.1
  obtain ⟨hx,hy⟩ := bucket_unique hr he' hs ht hn (hr' _ h₁) (hr' _ h₂)
    (hr' _ h₃) (hr' _ h₄) h h' hc
  exact Prod.ext (hi h₁ h₃ hx) (hi h₂ h₄ hy)

/-- Lemma 6.1 with all logarithmic losses removed. This counts every
ordered pair, works for any exact factorization, and allows every Y. -/
theorem quadratic_bound (hd : squareData F P U k e R A B) (hf : ∀ i ∈ F,P i=S i*T i)
    (Y : ℕ) :
    (collisions F S T Y).card ≤ B*(e*A+1)*Y^2 := by
  let Z := Icc 1 Y ×ˢ Icc 1 (B*Y) ×ˢ range (e*A+1)
  have hh : Z.card=B*(e*A+1)*Y^2 := by simp [Z,Nat.card_Icc];ring
  rw [←hh]
  refine card_le_card_of_injOn _ ?_ (code_unique hd hf Y)
  intro p hp
  obtain ⟨h₁,h₂,hs,hs',ht,ht',_,_⟩ := collision_data hd hf hp
  obtain ⟨_,hr,_,hm,_⟩ := hd
  exact mem_product.mpr ⟨mem_Icc.mpr ⟨hs,hs'⟩,mem_product.mpr ⟨mem_Icc.mpr ⟨ht,ht'⟩,
    mem_range.mpr (Nat.lt_succ_of_le
      (bucket_le hr (hm _ h₁).2.2.1 (hm _ h₂).2.2.1 e _ _))⟩⟩

end
end RoughParity
end
