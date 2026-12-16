module

public import TilingBoxes.CrossTerms

@[expose] public section
noncomputable section
namespace TilingBoxes
open Polynomial Finset Matrix

private def pairProduct {n : ℕ} (x : Fin n → ℤ[X]) :=
  ∏ j, ∏ i : Fin n, if i < j then x j - x i else 1

private theorem det_pairs {n : ℕ} (x : Fin n → ℤ[X]) :
    (vandermonde x).det = pairProduct x := by
  rw [det_vandermonde,pairProduct,prod_comm]
  exact prod_congr rfl fun i _ ↦ by
    rw [← prod_filter]
    congr 1
    ext
    simp

private theorem split_pairs {c b : ℕ} (x : Fin (c + b) → ℤ[X]) :
    pairProduct x =
    pairProduct (fun i : Fin c ↦ x (Fin.castAdd b i)) *
    ((∏ j : Fin b, ∏ i : Fin c, (x (Fin.natAdd c j) - x (Fin.castAdd b i))) *
      pairProduct (fun j : Fin b ↦ x (Fin.natAdd c j))) := by
  unfold pairProduct
  rw [Fin.prod_univ_add]
  congr 1
  · refine prod_congr rfl fun j _ ↦ ?_
    rw [Fin.prod_univ_add]
    have h (i : Fin b) : ¬Fin.natAdd c i < Fin.castAdd b j := by
      simp only [Fin.lt_def,Fin.val_natAdd,Fin.val_castAdd]; omega
    simp only [h,ite_false,prod_const_one,mul_one]
    simp only [Fin.lt_def,Fin.val_castAdd]
  · rw [← prod_mul_distrib]
    refine prod_congr rfl fun j _ ↦ ?_
    rw [Fin.prod_univ_add]
    have h (i : Fin c) : Fin.castAdd b i < Fin.natAdd c j := by
      simp only [Fin.lt_def,Fin.val_natAdd,Fin.val_castAdd]; omega
    simp only [h,ite_true]
    simp only [Fin.lt_def,Fin.val_natAdd,add_lt_add_iff_left]

private theorem scale_pairs {n : ℕ} (x : Fin n → ℤ[X]) (z : ℤ[X]) :
    pairProduct (fun i ↦ z * x i) = z^(n.choose 2) * pairProduct x := by
  have hp : z^(n.choose 2) = ∏ j : Fin n, ∏ i ∈ Iio j, z := by
    simp only [prod_const,Fin.card_Iio,prod_pow_eq_pow_sum]
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ i),sum_range_id,Nat.choose_two_right]
  rw [hp,pairProduct,pairProduct,← prod_mul_distrib]
  refine prod_congr rfl fun j _ ↦ ?_
  rw [← prod_filter,← prod_filter]
  have hs : univ.filter (fun i ↦ i < j) = Iio j := by ext; simp
  rw [hs,← prod_mul_distrib]
  exact prod_congr rfl fun i _ ↦ (mul_sub _ _ _).symm

private theorem gap_split (a b c : ℕ) :
    (gapV a b c).det =
    pairProduct (fun i : Fin c ↦ (X:ℤ[X])^i.val) *
    (cross a b c * ((X^a)^(b.choose 2) *
      pairProduct (fun j : Fin b ↦ (X:ℤ[X])^(c+j.val)))) := by
  rw [gapV,det_pairs,split_pairs,← scale_pairs]
  have h (i : Fin c) : outsideExp a c (Fin.castAdd b i).val = i.val := by simp [outsideExp]
  have h' (j : Fin b) : outsideExp a c (Fin.natAdd c j).val = c+j.val+a := by simp [outsideExp]
  simp only [h,h',cross]
  simp_rw [pow_add (X:ℤ[X]) (c+_) a,mul_comm _ ((X:ℤ[X])^a)]

theorem gap_ratio (a b c : ℕ) :
    (gapV a b c).det = (gapV 0 b c).det * (X^(a*b.choose 2) * volume a b c) := by
  rw [gap_split,gap_split,cross_ratio,pow_zero,one_pow,← pow_mul]
  ring

theorem gap_base_ne (b c : ℕ) : (gapV 0 b c).det ≠ 0 := by
  rw [gapV,det_vandermonde_ne_zero_iff]
  intro i j h
  apply Fin.ext
  simpa [outsideExp] using congrArg natDegree h

/-- The weighted determinant with its exact sign and monomial factor. -/
theorem carlitz_det (a b c : ℕ) :
    (carlitz a b c).det = X^(a*b.choose 2) * volume a b c := by
  apply mul_left_cancel₀ (gap_base_ne b c)
  rw [carlitz_vandermonde,gap_ratio]

end TilingBoxes
