module

public import TilingBoxes.SmithFactors
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval

@[expose] public section
noncomputable section
namespace TilingBoxes
open Polynomial Finset Matrix

def ordinary (a b c : ℕ) : Matrix (Fin a) (Fin a) ℤ :=
  Matrix.of fun i j ↦ column a b c j i

theorem signed_eval (a b c : ℕ) (i j : Fin a) :
    ordinary a b c i j = (-1:ℤ)^(c+i.val) * ((-1:ℤ)^j.val * eval 1 (weightedEntry a b c i j)) := by
  rw [ordinary,of_apply,weightedEntry]
  by_cases h : i.val ≤ b+j.val
  · rw [ite_eq_left h]
    have hx : (X - 1 : ℤ[X]) = X + C (-1:ℤ) := by simp [sub_eq_add_neg]
    rw [column,coeff_mul_X_pow',ite_eq_left h,hx,coeff_X_add_C_pow]
    by_cases hu : b+j.val-i.val ≤ b+c
    · rw [weighted_gaussian _ _ hu,eval_mul,eval_pow,eval_X,one_pow,one_mul,gaussian_one _ _ hu,
        ← mul_assoc,← pow_add]
      have he : c+i.val+j.val = (b+c-(b+j.val-i.val))+2*j.val := by omega
      rw [he,pow_add,pow_mul]
      norm_num
    · rw [Nat.choose_eq_zero_of_lt (lt_of_not_ge hu),weighted_above (lt_of_not_ge hu)]
      simp
  · rw [ite_eq_right h,column,coeff_mul_X_pow',ite_eq_right h]
    simp

def signProduct {a k : ℕ} (c : ℕ) (u v : Fin k ↪ Fin a) : ℤ :=
  (∏ i, (-1:ℤ)^(c+(u i).val)) * ∏ j, (-1:ℤ)^(v j).val

theorem signs_unit {a k : ℕ} (c : ℕ) (u v : Fin k ↪ Fin a) : IsUnit (signProduct c u v) := by
  unfold signProduct
  rw [prod_pow_eq_pow_sum,prod_pow_eq_pow_sum,← pow_add]
  exact (isUnit_one.neg).pow _

theorem signed_minors {a k : ℕ} (b c : ℕ) (u v : Fin k ↪ Fin a) :
    ((ordinary a b c).submatrix u v).det =
      signProduct c u v * eval 1 ((carlitz a b c).submatrix u v).det := by
  let A := ((carlitz a b c).map (evalRingHom (1:ℤ))).submatrix u v
  have he : (ordinary a b c).submatrix u v =
      Matrix.of (fun i j ↦ (-1:ℤ)^(c+(u i).val) *
        (Matrix.of fun i j ↦ (-1:ℤ)^(v j).val * A i j) i j) := by
    ext i j : 1
    exact signed_eval a b c _ _
  rw [he,det_mul_column,det_mul_row,signProduct,mul_assoc]
  have hm := (evalRingHom (1:ℤ)).map_det_submatrix (carlitz a b c) u v
  rw [show A.det = _ from hm.symm]
  rfl

theorem integer_minors {a k : ℕ} (b c : ℕ) (u v : Fin k ↪ Fin a) :
    eval 1 (minorProduct a b c k) ∣ ((ordinary a b c).submatrix u v).det := by
  rw [signed_minors]
  exact dvd_mul_of_dvd_right (_root_.map_dvd (evalRingHom (1:ℤ)) (polynomial_minors b c u v)) _

theorem ordinary_det (a b c : ℕ) :
    Associated (ordinary a b c).det (eval 1 (volume a b c)) := by
  let r := Function.Embedding.refl (Fin a)
  change Associated ((ordinary a b c).submatrix r r).det _
  rw [signed_minors,show (carlitz a b c).submatrix r r = carlitz a b c from rfl,
    carlitz_det,eval_mul,eval_pow,eval_X,one_pow,one_mul]
  exact associated_unit_mul_left _ _ (signs_unit c r r)

end TilingBoxes
