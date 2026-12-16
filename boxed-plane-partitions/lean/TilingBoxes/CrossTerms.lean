module

public import TilingBoxes.FrameDet
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Order.Interval.Finset.Fin

@[expose] public section
noncomputable section
namespace TilingBoxes
open Polynomial Finset Matrix

def rect (a b c : ℕ) : ℤ[X] :=
  ∏ j ∈ range b, ∏ i ∈ range c, (X^(a+j+i+1)-1)

theorem qB_ne (a : ℕ) : qB a ≠ 0 := by
  refine prod_ne_zero_iff.mpr fun i _ ↦ prod_ne_zero_iff.mpr fun j _ h ↦ ?_
  simpa using congrArg (eval (0:ℤ)) h

theorem qB_decomp (a b : ℕ) :
    qB (a+b) = qB a * ∏ j ∈ range b, qFactorial (a+j) := by
  rw [qB,prod_range_add]
  rfl

theorem rect_eq (a b c : ℕ) :
    rect a b c * qB (a+b) * qB (a+c) = qB (a+b+c) * qB a := by
  rw [qB_decomp a b,show a+b+c = a+c+b by omega,qB_decomp (a+c) b]
  have he : rect a b c * ∏ j ∈ range b, qFactorial (a+j) =
      ∏ j ∈ range b, qFactorial (a+c+j) := by
    rw [rect,← prod_mul_distrib]
    refine prod_congr rfl fun j _ ↦ ?_
    rw [show a+c+j = a+j+c by omega,qFactorial,qFactorial,
      prod_range_add (fun j ↦ (X^(j+1)-1:ℤ[X])) (a+j) c,mul_comm]
  rw [mul_left_comm (rect a b c),he]
  ring

theorem rect_ratio (a b c : ℕ) : rect a b c = rect 0 b c * volume a b c := by
  have h₀ := rect_eq 0 b c
  rw [zero_add,zero_add,show qB 0 = 1 by simp [qB],mul_one] at h₀
  apply mul_right_cancel₀ (qB_ne (a+b))
  apply mul_right_cancel₀ (qB_ne (a+c))
  apply mul_right_cancel₀ (qB_ne (b+c))
  rw [rect_eq]
  calc
    _ = rect 0 b c * (qB (a+b+c) * qB a * qB b * qB c) := by rw [← h₀];ring
    _ = _ := by rw [← macmahon];ring

def cross (a b c : ℕ) : ℤ[X] :=
  ∏ j : Fin b, ∏ i : Fin c, (X^(c+j.val+a)-X^i.val)

theorem cross_eq (a b c : ℕ) :
    cross a b c = (∏ i ∈ range c, (X:ℤ[X])^i)^b * rect a b c := by
  unfold cross rect
  rw [Fin.prod_univ_eq_prod_range (fun j ↦ ∏ i : Fin c, ((X:ℤ[X])^(c+j+a)-X^i.val)),
    ← show (∏ _j ∈ range b, ∏ i ∈ range c, (X:ℤ[X])^i) = (∏ i ∈ range c, (X:ℤ[X])^i)^b
      by rw [prod_const,card_range],← prod_mul_distrib]
  refine prod_congr rfl fun j _ ↦ ?_
  rw [Fin.prod_univ_eq_prod_range (fun i ↦ ((X:ℤ[X])^(c+j+a)-X^i)),
    ← prod_range_reflect (fun i ↦ ((X:ℤ[X])^(a+j+i+1)-1)) c,← prod_mul_distrib]
  refine prod_congr rfl fun i hi ↦ ?_
  have := mem_range.mp hi
  rw [mul_sub,mul_one,← pow_add,show i+(a+j+(c-1-i)+1) = c+j+a by omega]

theorem cross_ratio (a b c : ℕ) : cross a b c = cross 0 b c * volume a b c := by
  rw [cross_eq,cross_eq,rect_ratio,mul_assoc]

end TilingBoxes
