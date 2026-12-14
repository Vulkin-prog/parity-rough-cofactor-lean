module

public import RoughParity.Norm

/-! # A uniform divisor estimate for a reflected ratio -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace RoughParity
@[expose] public section


variable {s t N : ℕ} {α : Type} {S : Finset α} {x y : α → ℕ} {tag : α → Bool × Bool}

/-- Each solution admits two choices of orientation in each coordinate.
The same argument covers a square discriminant and either vanishing root. -/
theorem count_norm (hst : t<s) (ht : 0<t) (hn : 0<N)
    (hs : ∀ a ∈ S,x a≤N ∧ y a≤N ∧ rel (N^2) s t (x a) (y a))
    (hi : ∀ a ∈ S,∀ b ∈ S, tag a=tag b → x a=x b → y a=y b → a=b) :
    S.card ≤ (normK N s t).divisors.card*((level N+1)*4) := by
  obtain ⟨c,d,hc,hd⟩ := exists_sq_mul_squarefree (s*t)
  have hsp : 0<s := ht.trans hst
  have hc' : 0<c := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h,hsp.ne',ht.ne'] at hc
  have hd' := Nat.pos_of_ne_zero hd.ne_zero
  have hcs : c≤s := by
    have hh : c^2≤s*t := hc ▸ Nat.le_mul_of_pos_right _ hd'
    nlinarith
  have hk : normK N s t ≠ 0 := by
    have := Nat.sub_pos_of_lt hst
    unfold normK
    positivity
  apply divisor_clusters (x:=fun a => (t:ℤ)*x a) (y:=fun a => (c:ℤ)*y a)
    hk hd (fun a h => divisibility hst hc (hs a h).2.2)
  intro V hv hg
  let I := range (level N+1) ×ˢ (univ : Finset (Bool × Bool))
  have hl (a) (ha : a∈V) (b) (hb : b∈V) (hlt : x a<x b) : level (x a)<level (x b) :=
    norm_spacing hst ht hn hc' hcs (hs _ (hv ha)).1 (hs _ (hv hb)).1
      (hs _ (hv ha)).2.2 (hs _ (hv hb)).2.2 (hg a ha b hb) hlt
  apply count_image (T:=I) (fun a => (level (x a),tag a))
  · intro a ha
    have hx := (hs _ (hv ha)).1
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
      (Nat.log_mono_right (b:=2) (Nat.mul_le_mul_right 2 (Nat.pow_le_pow_left hx 2)))),mem_univ _⟩
  · intro a ha b hb h
    obtain ⟨he,he'⟩ := Prod.mk.inj h
    have hx : x a=x b := le_antisymm
      (le_of_not_gt (fun h => (hl b hb a ha h).ne he.symm))
      (le_of_not_gt (fun h => (hl a ha b hb h).ne he))
    apply hi _ (hv ha) _ (hv hb) he' hx
    exact rel_y hsp ((congrArg (fun r => rel (N^2) s t r (y a)) hx).mp (hs _ (hv ha)).2.2)
      (hs _ (hv hb)).2.2
  · simp [I]

end
end RoughParity
end
