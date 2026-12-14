module

public import RoughParity.Narrow

/-! # Positive reciprocal mass and the cost of factors at tiny primes -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace RoughParity
@[expose] public section


variable {x y u v z : ℝ} {X N K : ℕ}

/-- A sharp elementary lower bound on reciprocal prime mass in (x,y]. -/
theorem reciprocal_band (hx : 1≤x) (hxy : x≤y) :
    log y-log x-(3+log 2+log 4) ≤
      log y*∑ p ∈ ⌊y⌋₊.primesLE \ ⌊x⌋₊.primesLE,1/(p:ℝ) := by
  have hs : ⌊x⌋₊.primesLE ⊆ ⌊y⌋₊.primesLE := by
    intro p h
    obtain ⟨hp,hq⟩ := Nat.mem_primesLE.mp h
    exact Nat.mem_primesLE.mpr ⟨hp.trans (Nat.floor_mono hxy),hq⟩
  have ht := sum_sdiff (f:=weight) hs
  apply le_trans (b:=∑ p ∈ ⌊y⌋₊.primesLE \ ⌊x⌋₊.primesLE,weight p)
  · linarith [(mertens_effective hx).2,(mertens_effective (hx.trans hxy)).1]
  rw [mul_sum]
  apply sum_le_sum
  intro p h
  obtain ⟨hp,hq⟩ := Nat.mem_primesLE.mp (mem_sdiff.mp h).1
  rw [weight,←mul_div_assoc,mul_one]
  exact div_le_div_of_nonneg_right (log_le_log (Nat.cast_pos.mpr hq.pos)
    ((Nat.le_floor_iff (by linarith)).mp hp)) (Nat.cast_nonneg _)

theorem power_supply (hu : 0<u) (hv : u<v) (hz : 1<z)
    (h : 2*(3+log 2+log 4) ≤ (v-u)*log z) :
    (v-u)/(2*v) ≤ ∑ p ∈ ⌊z^v⌋₊.primesLE \ ⌊z^u⌋₊.primesLE,1/(p:ℝ) := by
  have h₁ := reciprocal_band (Real.one_le_rpow hz.le hu.le)
    (Real.rpow_le_rpow_of_exponent_le hz.le hv.le)
  rw [Real.log_rpow (by linarith : 0<z),Real.log_rpow (by linarith : 0<z)] at h₁
  rw [div_le_iff₀ (by linarith : 0<2*v)]
  apply le_of_mul_le_mul_left _ (log_pos hz)
  linarith

theorem log_small_factorial (P : Finset ℕ) (N : ℕ) :
    ∑ n ∈ Icc 1 N,log (small P n) = log (small P N.factorial) := by
  induction N with
  | zero => simp [small]
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega),ih,Nat.factorial_succ,small_mul _ (by omega)
      (Nat.factorial_pos _),Nat.cast_mul,log_mul
        (Nat.cast_ne_zero.mpr (small_pos _ _).ne') (Nat.cast_ne_zero.mpr (small_pos _ _).ne'),
      add_comm]

/-- Tiny primes can be discarded *before* looking at any marked population. -/
theorem small_average (hy : 1≤y) (N : ℕ) :
    (∑ n ∈ Icc 1 N,log (small ⌊y⌋₊.primesLE n)) ≤ 4*N*log y := by
  rw [log_small_factorial,small,Nat.cast_prod]
  have hp (p) (h : p∈⌊y⌋₊.primesLE) := (Nat.mem_primesLE.mp h).2
  rw [log_prod (fun p h => Nat.cast_ne_zero.mpr (pow_pos (hp p h).pos _).ne')]
  apply le_trans _ ((mul_le_mul_of_nonneg_left (log_prime_sum hy)
    (by positivity : (0:ℝ)≤2*N)).trans_eq (by ring))
  rw [mul_sum]
  apply sum_le_sum
  intro p h
  rw [Nat.cast_pow,log_pow,weight,←mul_div_assoc,le_div_iff₀ (Nat.cast_pos.mpr (hp p h).pos),
    mul_comm _ (p:ℝ),←mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast power_ceiling (hp p h) N)
    (log_natCast_nonneg p)

end
end RoughParity
end
