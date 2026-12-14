module

public import RoughParity.BasisData
public import RoughParity.ReflectPairs

/-! # Counting all reflected collisions at finite height -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace RoughParity
public section


variable {N X Y : ℕ} {S T : ℕ → ℕ}

/-- Finite estimate uniform in the centre N, the cap and the factorization.
There are no conditions on the prime factors of the removed part. -/
theorem reflect_count (hx : 24≤X) (h₁ : 3*X≤N) (h₂ : N≤4*X) (hy : Y≤X)
    (hf : ∀ n ∈ rows X,reflected N n=S n*T n) :
    (reflectPairs X N S T Y).card ≤ Y^2*loss X := by
  let F := reflectPairs X N S T Y
  let Q := Icc 1 Y ×ˢ Icc 1 (6*Y)
  have hx' : 0<X := by omega
  have hn : 0<N := by omega
  have hd (p) (h : p∈F) := reflected_data hx' h₁ h₂ hf h
  have hu : (level N+1)≤level (4*X)+1 :=
    Nat.add_le_add_right (Nat.log_mono_right (b:=2)
      (Nat.mul_le_mul_right 2 (Nat.pow_le_pow_left h₂ 2))) _
  rw [loss,show Y^2*(24*maxTau X*(level (4*X)+1))=Y*(6*Y)*(maxTau X*((level (4*X)+1)*4))
    by ring]
  apply count_fibres (T:=Q) (fun p => (S p.1,S p.2))
  · intro p hp
    obtain ⟨a,b,c,d,_⟩ := hd p hp
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨a,b⟩,mem_Icc.mpr ⟨c,d⟩⟩
  · simp [Q,Nat.card_Icc]
  rintro ⟨s,t⟩ hq V hv
  apply count_nonempty
  rintro ⟨p,hp⟩
  obtain ⟨ha,hb⟩ := mem_product.mp hq
  obtain ⟨hs,hs'⟩ := mem_Icc.mp ha
  obtain ⟨ht,ht'⟩ := mem_Icc.mp hb
  change 1≤s at hs
  change 1≤t at ht
  change s≤Y at hs'
  change t≤6*Y at ht'
  have he (q) (h : q∈V) : S q.1=s ∧ S q.2=t := Prod.mk.inj (hv q h).2
  have hh (q) (h : q∈V) : radius N q.1≤N ∧ radius N q.2≤N ∧
      rel (N^2) s t (radius N q.1) (radius N q.2) := by
    rw [←(he q h).1,←(he q h).2]
    exact (hd q (hv q h).1).2.2.2.2.2
  have hne : s≠t := by
    rw [←(he p hp).1,←(he p hp).2]
    exact (hd p (hv p hp).1).2.2.2.2.1
  rcases lt_or_gt_of_ne hne with h|h
  · refine le_trans (count_norm (x:=fun q => radius N q.2) (y:=fun q => radius N q.1)
      (tag:=sides N) h hs hn (fun q hq => ⟨(hh q hq).2.1,(hh q hq).1,
        rel_flip (hh q hq).2.2⟩) (fun _ _ _ _ ht₁ ht₂ ht₃ => radius_pair ht₁ ht₃ ht₂)) ?_
    exact Nat.mul_le_mul (norm_height hx h₂ (by omega) (by omega)) (Nat.mul_le_mul_right _ hu)
  exact (count_norm (x:=fun q => radius N q.1) (y:=fun q => radius N q.2)
    (tag:=sides N) h ht hn hh (fun _ _ _ _ => radius_pair)).trans
    (Nat.mul_le_mul (norm_height hx h₂ (by omega) (by omega)) (Nat.mul_le_mul_right _ hu))

end
end RoughParity
end
