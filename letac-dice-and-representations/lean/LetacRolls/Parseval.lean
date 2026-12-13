module

public import LetacRolls.Orthogonal

@[expose] public section
noncomputable section
namespace Letac.Rolls
open Finset Polynomial
open scoped ComplexConjugate

theorem pointwise {x y z : ℂ} (h : x*y = z*z) :
    -(x*conj y).re ≤ (z*conj z).re := by
  have hle := (abs_le.mp (Complex.abs_re_le_norm (x*conj y))).1
  have he : ‖x*conj y‖ = (z*conj z).re := by
    rw [norm_mul,Complex.norm_conj,← norm_mul,h,norm_mul,← sq,Complex.mul_conj,
      Complex.ofReal_re,Complex.sq_norm]
  linarith

/-- Sample on a cycle longer than the support width, so differences of
distinct labels do not alias. -/
theorem coefficient_bound (B : Die) (f g r : ℤ → ℚ) (h : mask B f * mask B g = mask B r * mask B r) :
    -(∑ i ∈ B.labels, f i*g i) ≤ ∑ i ∈ B.labels, r i*r i := by
  let n := (B.labels.max' B.nonempty-base B).toNat+1
  have hn : 0 < n := Nat.succ_pos _
  obtain ⟨z,hz⟩ : ∃ z : ℂ, IsPrimitiveRoot z n := ⟨_,Complex.isPrimitiveRoot_exp n hn.ne'⟩
  have ht (i) (hi : i ∈ B.labels) : (i-base B).toNat < n := by
    have := B.labels.le_max' _ hi
    unfold n
    omega
  have he (k : ℕ) : wave B f (z^k)*wave B g (z^k) = wave B r (z^k)*wave B r (z^k) := by
    rw [wave,wave,wave,← map_mul,h,map_mul]
  have hl := sum_le_sum (s:=range n) (fun k _ ↦ pointwise (he k))
  rw [sum_neg_distrib,← Complex.re_sum,← Complex.re_sum,discrete hz B ht,
    discrete hz B ht] at hl
  have hh : -(∑ i ∈ B.labels, (f i:ℝ)*g i) ≤ ∑ i ∈ B.labels, (r i:ℝ)*r i := by
    apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ) by exact_mod_cast hn)
    simpa [Complex.mul_re,Complex.re_sum] using hl
  exact_mod_cast hh

end Letac.Rolls
