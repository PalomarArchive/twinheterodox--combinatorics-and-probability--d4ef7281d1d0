module

public import TilingBoxes.Gaussian
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.RingTheory.Ideal.Maps

@[expose] public section
noncomputable section
namespace TilingBoxes
open Polynomial Finset

private def regularized (n : ℕ) : ℤ[X] := ∏ i ∈ range n, ∑ j ∈ range (i+1), X^j

private theorem regularized_eq (n : ℕ) :
    qFactorial n = regularized n * (X-1)^n := by
  have h : (X-1:ℤ[X])^n = ∏ _i ∈ range n, (X-1:ℤ[X]) := by simp
  rw [regularized,h,← prod_mul_distrib]
  exact prod_congr rfl fun _ _ ↦ (geom_sum_mul _ _).symm

private theorem regularized_one (n : ℕ) : eval 1 (regularized n) = (n.factorial:ℤ) := by
  induction n with
  | zero => simp [regularized]
  | succ n ih =>
    rw [regularized,prod_range_succ,eval_mul,← regularized,ih,Nat.factorial_succ]
    simp [eval_finsetSum,mul_comm]

/-- Removing the common powers of X-1 makes specialization at one legitimate. -/
theorem gaussian_one (N k : ℕ) (hk : k ≤ N) :
    eval 1 (gaussian N k) = (N.choose k:ℤ) := by
  have hx : (X-1:ℤ[X]) ≠ 0 := by intro e; simpa using congrArg (eval (0:ℤ)) e
  have h : gaussian N k * regularized k * regularized (N-k) = regularized N := by
    apply mul_right_cancel₀ (pow_ne_zero N hx)
    rw [← regularized_eq,← gaussian_factorial N k hk,regularized_eq,regularized_eq]
    have hpow : (X-1:ℤ[X])^N = (X-1)^k * (X-1)^(N-k) := by
      rw [← pow_add,Nat.add_sub_of_le hk]
    rw [hpow]
    ring
  have he := congrArg (eval (1:ℤ)) h
  simp only [eval_mul,regularized_one] at he
  have ha : (k.factorial:ℤ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
  have hb : ((N-k).factorial:ℤ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  apply mul_right_cancel₀ ha
  apply mul_right_cancel₀ hb
  rw [he]
  exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hk).symm

theorem interval_integer_ideal (N : ℕ) {l u : ℕ} (hlu : l ≤ u) (hu : u ≤ N) :
    Ideal.span ((fun k ↦ (N.choose k:ℤ)) '' (↑(Icc l u) : Set ℕ)) =
      Ideal.span ({eval 1 (commonProduct N l u)} : Set ℤ) := by
  have h := congrArg (Ideal.map (evalRingHom (1:ℤ))) (interval_ideal N hlu)
  rw [Ideal.map_span,Ideal.map_span,Set.image_image,Set.image_singleton] at h
  have he : (fun k ↦ evalRingHom (1:ℤ) (gaussian N k)) '' (↑(Icc l u) : Set ℕ) =
      (fun k ↦ (N.choose k:ℤ)) '' (↑(Icc l u) : Set ℕ) :=
    Set.image_congr fun k hk ↦ gaussian_one N k ((mem_Icc.mp hk).2.trans hu)
  rw [← he]
  exact h

end TilingBoxes
