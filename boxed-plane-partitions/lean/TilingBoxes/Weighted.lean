module

public import TilingBoxes.EntryIdeal

@[expose] public section
noncomputable section
namespace TilingBoxes
open Polynomial Finset

private theorem qFactorial_ne (N : ℕ) : qFactorial N ≠ 0 := by
  refine prod_ne_zero_iff.mpr fun j _ h ↦ ?_
  simpa using congrArg (eval (0:ℤ)) h

private theorem qFactorial_step (N : ℕ) :
    qFactorial (N+1) = qFactorial N * (X^(N+1)-1) := by
  exact prod_range_succ _ _

private theorem gaussian_pascal {N k : ℕ} (h : k + 1 ≤ N) :
    gaussian (N+1) (k+1) = gaussian N (k+1) + X^(N-k) * gaussian N k := by
  have h₁ := gaussian_factorial N (k+1) h
  have h₂ := gaussian_factorial N k (by omega)
  have h₃ := gaussian_factorial (N+1) (k+1) (by omega)
  rw [Nat.add_sub_add_right] at h₃
  have he : qFactorial (N-k) = qFactorial (N-(k+1)) * (X^(N-k)-1) := by
    simpa only [show N-(k+1)+1 = N-k by omega] using qFactorial_step (N-(k+1))
  have hp : (X:ℤ[X])^(N+1) = X^(N-k) * X^(k+1) := by
    rw [← pow_add,show N-k+(k+1) = N+1 by omega]
  apply mul_right_cancel₀ (qFactorial_ne (k+1))
  apply mul_right_cancel₀ (qFactorial_ne (N-k))
  rw [h₃, qFactorial_step N, hp]
  calc
    _ = (gaussian N (k+1) * qFactorial (k+1) * qFactorial (N-(k+1))) * (X^(N-k)-1) +
        X^(N-k) * (gaussian N k * qFactorial k * qFactorial (N-k)) * (X^(k+1)-1) := by
      rw [h₁,h₂]
      ring
    _ = _ := by rw [he, qFactorial_step k]; ring

/-- Coefficient of x^k in the weighted generating polynomial, with q represented by X. -/
def weighted (N k : ℕ) : ℤ[X] :=
  (∏ i ∈ range N, (1 + C ((X:ℤ[X])^i) * X : Polynomial (ℤ[X]))).coeff k

theorem weighted_step (N k : ℕ) :
    weighted (N+1) (k+1) = weighted N (k+1) + X^N * weighted N k := by
  unfold weighted
  rw [prod_range_succ,mul_add,mul_one,coeff_add,← mul_assoc,coeff_mul_X,coeff_mul_C,mul_comm _ (X^N)]

private theorem weighted_zero (N : ℕ) : weighted N 0 = 1 := by
  induction N with
  | zero => simp [weighted]
  | succ N ih =>
    unfold weighted at *
    rw [prod_range_succ,mul_add,mul_one,coeff_add,← mul_assoc,coeff_mul_X_zero,add_zero,ih]

theorem weighted_above {N k : ℕ} (h : N < k) : weighted N k = 0 := by
  induction N generalizing k with
  | zero => simp [weighted,coeff_one, Nat.ne_of_gt h]
  | succ N ih =>
    obtain _ | k := k
    · omega
    rw [weighted_step, ih (by omega), ih (by omega),mul_zero,add_zero]

private theorem choose_step (k : ℕ) : (k+1).choose 2 = k + k.choose 2 := by
  rw [Nat.choose_succ_succ' k 1, Nat.choose_one_right]

/-- Finite q-binomial theorem in the coefficient normalization of the Carlitz matrix. -/
theorem weighted_gaussian (N k : ℕ) (hk : k ≤ N) :
    weighted N k = X^(k.choose 2) * gaussian N k := by
  induction N generalizing k with
  | zero =>
    have h : k = 0 := by omega
    subst k
    simp [weighted_zero,gaussian,carries]
  | succ N ih =>
    obtain _ | k := k
    · have hg := gaussian_factorial (N+1) 0 (by omega)
      rw [Nat.sub_zero,show qFactorial 0 = 1 by simp [qFactorial],mul_one] at hg
      have h₀ : gaussian (N+1) 0 = 1 := mul_right_cancel₀ (qFactorial_ne _) (hg.trans (one_mul _).symm)
      simp [h₀,weighted_zero]
    rw [weighted_step,ih k (by omega),choose_step]
    by_cases h : k = N
    · subst k
      have hg (n : ℕ) : gaussian n n = 1 := by
        have h₁ := gaussian_factorial n n le_rfl
        rw [Nat.sub_self,show qFactorial 0 = 1 by simp [qFactorial],mul_one] at h₁
        exact mul_right_cancel₀ (qFactorial_ne _) (h₁.trans (one_mul _).symm)
      rw [weighted_above (by omega),hg,hg,zero_add,pow_add,mul_assoc]
    · rw [ih (k+1) (by omega),gaussian_pascal (by omega),choose_step,
        show (X:ℤ[X])^N = X^k * X^(N-k) by rw [← pow_add,Nat.add_sub_of_le (by omega : k ≤ N)],
        pow_add]
      ring

end TilingBoxes
