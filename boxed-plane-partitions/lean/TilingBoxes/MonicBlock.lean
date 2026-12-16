module

public import TilingBoxes.SmithChain
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Algebra.Polynomial.Eval.Degree

@[expose] public section
noncomputable section
namespace TilingBoxes
open Polynomial Finset Matrix

/-- The monic polynomial whose reversed coefficients give the weighted entries. -/
def rootBlock (N : ℕ) : Polynomial (ℤ[X]) :=
  ∏ i ∈ range N, (X - C (-((X:ℤ[X])^i)))

theorem rootBlock_degree (N : ℕ) : (rootBlock N).natDegree = N := by
  rw [rootBlock,natDegree_finsetProd_X_sub_C_eq_card,card_range]

theorem rootBlock_top (N : ℕ) : (rootBlock N).coeff N = 1 := by
  have hm : (rootBlock N).Monic := monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _
  simpa only [rootBlock_degree] using hm.coeff_natDegree

theorem rootBlock_eval {N i : ℕ} (hi : i < N) :
    (rootBlock N).eval (-X^i) = 0 := by
  rw [rootBlock,eval_prod]
  exact prod_eq_zero (mem_range.mpr hi) (by simp)

theorem rootBlock_rev (N : ℕ) :
    (rootBlock N).reverse =
    ∏ i ∈ range N, (1 + C ((X:ℤ[X])^i) * X : Polynomial (ℤ[X])) := by
  induction N with
  | zero => simp [rootBlock,reverse]
  | succ N ih =>
    rw [rootBlock,prod_range_succ,← rootBlock,reverse_mul_of_domain,ih,prod_range_succ]
    rw [map_neg,sub_neg_eq_add,reverse_add_C]
    simp [reverse]

theorem rootBlock_coeff {N k : ℕ} (hk : k ≤ N) :
    (rootBlock N).coeff (N-k) = weighted N k := by
  rw [weighted,← rootBlock_rev,coeff_reverse,rootBlock_degree,revAt_le hk]

def carlitz (a b c : ℕ) : Matrix (Fin a) (Fin a) (ℤ[X]) := Matrix.of (weightedEntry a b c)

theorem carlitz_coeff (a b c : ℕ) (i j : Fin a) :
    (rootBlock (c+b) * X^j.val).coeff (c+i.val) = carlitz a b c i j := by
  rw [carlitz,of_apply,weightedEntry,coeff_mul_X_pow']
  by_cases h : j.val ≤ c+i.val
  · rw [ite_eq_left h]
    split
    · rw [← rootBlock_coeff (by omega : b+j.val-i.val ≤ b+c),show b+c = c+b by omega,
        show c+b-(b+j.val-i.val) = c+i.val-j.val by omega]
    · exact coeff_eq_zero_of_natDegree_lt (by rw [rootBlock_degree];omega)
  · rw [ite_eq_right h,ite_eq_left (by omega),weighted_above (by omega)]

theorem rootBlock_sum (N a : ℕ) (i : Fin N) (j : Fin a) :
    ∑ k ∈ range (N+a), (-(X:ℤ[X])^i.val)^k * (rootBlock N * X^j.val).coeff k = 0 := by
  have hg : (rootBlock N * X^j.val).natDegree < N+a := by
    have hne : rootBlock N ≠ 0 := by
      intro h
      simpa [h] using rootBlock_top N
    rw [natDegree_mul_X_pow _ hne,rootBlock_degree]
    omega
  simp_rw [mul_comm ((-(X:ℤ[X])^i.val)^_)]
  rw [← eval_eq_sum_range' hg,eval_mul,rootBlock_eval i.isLt,zero_mul]

end TilingBoxes
