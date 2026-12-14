module

public import RoughParity.BasisData
public import RoughParity.Hyperbola

/-! # Exact product counts and residue fluctuation norms -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace RoughParity
public section


variable {q c : ℕ} {A B : Finset ℕ}

theorem hits_formula (A B : Finset ℕ) (hq : 0<q) (c : ℕ) :
    (hits A B q c:ℝ)=∑ p ∈ curve q c,hist A q p.1 * hist B q p.2 := by
  let S := (A ×ˢ B).filter fun p => p.1*p.2≡c [MOD q]
  let f (p : ℕ × ℕ) := (p.1%q,p.2%q)
  have hm (p) (hp : p∈S) : f p∈curve q c := by
    obtain ⟨_,he⟩ := mem_filter.mp hp
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ hq),
      mem_range.mpr (Nat.mod_lt _ hq)⟩,?_⟩
    exact Nat.ModEq.trans (Nat.mul_mod _ _ _).symm he
  change (S.card:ℝ)=_
  rw [card_eq_sum_card_fiberwise (f:=f) (t:=curve q c) hm,Nat.cast_sum]
  apply sum_congr rfl
  intro p hp
  have hh : S.filter (fun z => f z=p)=
      (A.filter fun a => a%q=p.1) ×ˢ (B.filter fun b => b%q=p.2) := by
    ext ⟨a,b⟩
    simp only [S,f,mem_filter,mem_product]
    constructor
    · rintro ⟨⟨⟨ha,hb⟩,_⟩,h⟩
      exact ⟨⟨ha,congrArg Prod.fst h⟩,hb,congrArg Prod.snd h⟩
    rintro ⟨⟨ha,h₁⟩,hb,h₂⟩
    refine ⟨⟨⟨ha,hb⟩,?_⟩,Prod.ext h₁ h₂⟩
    change a*b%q=c%q
    rw [Nat.mul_mod,h₁,h₂]
    exact (mem_filter.mp hp).2
  rw [hh,card_product,Nat.cast_mul]
  rfl

theorem projected_error (A : Finset ℕ) {f : ℕ × ℕ → ℕ}
    (hi : Set.InjOn f (↑(curve q c))) (hm : ∀ p ∈ curve q c,f p ∈ range q) :
    ∑ p ∈ curve q c,errorAt A q (f p)^2 ≤ variance A q := by
  simp only [errorAt,sq_abs]
  exact sum_le_sum_of_injOn f hi
    (fun u hu => by obtain ⟨p,hp,rfl⟩ := mem_image.mp hu;exact hm p hp)
    (fun _ _ => le_rfl) (fun _ _ _ => sq_nonneg _)

theorem variance_nn (A : Finset ℕ) (q : ℕ) : 0≤variance A q :=
  sum_nonneg fun _ _ => sq_nonneg _

end
end RoughParity
end
