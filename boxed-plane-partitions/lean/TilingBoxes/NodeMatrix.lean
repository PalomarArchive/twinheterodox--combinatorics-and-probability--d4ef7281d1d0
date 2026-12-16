module

public import TilingBoxes.NodeDivisibility
public import Mathlib.LinearAlgebra.Matrix.Adjugate

@[expose] public section
noncomputable section
namespace TilingBoxes
open Polynomial Finset Matrix

def nodePoly (a b c : ℕ) (j : Fin (c + b)) : Polynomial (ℤ[X]) :=
  ∏ i ∈ univ.erase j, (X - C ((X:ℤ[X])^(outsideExp a c i.val)))

def testsAt (a b c : ℕ) : Matrix (Fin (c+b)) (Fin (c+b)) (ℤ[X]) :=
  Matrix.of fun j i ↦ (nodePoly a b c j).coeff i.val

theorem tests_eval (a b c : ℕ) (j : Fin (c + b)) (r : ℕ) :
    ∑ i : Fin (c+b), testsAt a b c j i * ev (c+b) i r =
      (-1:ℤ[X])^r * nodeProduct a b c j r := by
  have hg : (nodePoly a b c j).natDegree < c+b := by
    rw [nodePoly,natDegree_finsetProd_X_sub_C_eq_card,card_erase_of_mem (mem_univ _),
      card_univ,Fintype.card_fin]
    have := j.isLt
    omega
  have hp : nodeProduct a b c j r = (nodePoly a b c j).eval (X^r) := by
    rw [nodePoly,eval_prod]
    simp only [eval_sub,eval_X,eval_C,nodeProduct]
  rw [hp,eval_eq_sum_range' hg,← Fin.sum_univ_eq_sum_range,mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [testsAt,of_apply,ev,neg_pow,← pow_mul,← pow_mul,Nat.mul_comm i.val,mul_left_comm]

def pivot (a b c : ℕ) (j : Fin (c + b)) : ℤ[X] :=
  (-1:ℤ[X])^outsideExp a c j.val * nodeProduct a b c j (outsideExp a c j.val)

theorem tests_outside (a b c : ℕ) :
    testsAt a b c * outsideV a b c = diagonal (pivot a b c) := by
  ext j k : 1
  rw [Matrix.mul_apply]
  simp only [outsideV,of_apply]
  rw [tests_eval]
  by_cases he : j = k
  · subst k
    rw [diagonal_apply_eq,pivot]
  · have h : nodeProduct a b c j (outsideExp a c k.val) = 0 :=
      prod_eq_zero (mem_erase.mpr ⟨Ne.symm he,mem_univ k⟩) (sub_self _)
    rw [h,mul_zero,diagonal_apply_ne _ he]

theorem pivot_ne (a b c : ℕ) (j : Fin (c + b)) : pivot a b c j ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (by simp)) (node_self_ne a b c j)

theorem tests_det_ne (a b c : ℕ) : (testsAt a b c).det ≠ 0 := by
  have h := congrArg Matrix.det (tests_outside a b c)
  rw [det_mul,det_diagonal] at h
  exact left_ne_zero_of_mul (h.symm ▸ prod_ne_zero_iff.mpr fun j _ ↦ pivot_ne a b c j)

theorem poly_left_cancel {n m : ℕ} {A : Matrix (Fin n) (Fin n) (ℤ[X])}
    (ha : A.det ≠ 0) {B C : Matrix (Fin n) (Fin m) (ℤ[X])} (h : A * B = A * C) : B = C := by
  have he := congrArg (fun x ↦ A.adjugate * x) h
  simp only [← Matrix.mul_assoc,adjugate_mul,Matrix.smul_mul,Matrix.one_mul] at he
  ext i j : 1
  exact mul_left_cancel₀ ha (congrArg (fun x ↦ x i j) he)

theorem gap_solver (a b c : ℕ) :
    ∃ Y : Matrix (Fin (c+b)) (Fin a) (ℤ[X]),
      outsideV a b c * Y = clearing a b c • coords (ev (c+b)) c a := by
  have h (j : Fin (c+b)) (l : Fin a) : pivot a b c j ∣
      (clearing a b c • (testsAt a b c * coords (ev (c+b)) c a)) j l := by
    rw [pivot,(associated_unit_mul_left _ _ ((isUnit_one.neg).pow _)).dvd_iff_dvd_left,
      Matrix.smul_apply,Matrix.mul_apply]
    simp only [coords,of_apply,smul_eq_mul]
    rw [tests_eval,mul_left_comm]
    exact dvd_mul_of_dvd_right (node_dvd a b c j l) _
  choose g hg using h
  refine ⟨Matrix.of g,poly_left_cancel (tests_det_ne a b c) ?_⟩
  rw [← Matrix.mul_assoc,tests_outside,Matrix.mul_smul]
  ext i j : 1
  rw [diagonal_mul,of_apply,← hg]

end TilingBoxes
