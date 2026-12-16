module

public import LetacRolls.Factors
public import Mathlib.RingTheory.Polynomial.RationalRoot
public import Mathlib.Tactic.ComputeDegree

@[expose] public section
noncomputable section
namespace Letac.Rolls
open Expr Polynomial

namespace Tables

def disc (p : Expr) : ℤ := p.m^2*p.l^2-4*p.l^3-4*p.m^3*p.k-27*p.k^2+18*p.m*p.l*p.k

variable {a : ℝ} {p : Expr}

structure Branch (p : Expr) (a : ℝ) : Prop where
  n : p.n=1
  o : p.o=0
  negative : disc p < 0
  root : atReal a p = 0
  bounds : 0 < a ∧ a < 1

def first (p : Expr) (a : ℝ) := p.m+a
def second (p : Expr) (a : ℝ) := p.l+a*first p a

theorem Branch.equation (h : Branch p a) :
    (p.k:ℝ) = -a * second p a := by
  have he := h.root
  simp only [atReal,h.n,h.o,Int.cast_one,Int.cast_zero] at he
  unfold second first
  linear_combination he

theorem Branch.gap (h : Branch p a) :
    0 < 4*second p a-(first p a)^2 := by
  have hd : (disc p : ℝ) < 0 := by exact_mod_cast h.negative
  have eq : (disc p : ℝ) = ((first p a)^2-4*second p a)*
      (a^2+first p a*a+second p a)^2 := by
    unfold disc
    push_cast
    rw [h.equation]
    unfold second first
    ring
  rw [eq] at hd
  by_contra! h'
  exact hd.not_ge (mul_nonneg (by linarith) (sq_nonneg _))

theorem Branch.split (h : Branch p a) (x : ℝ) :
    atReal x p = (x-a)*(x^2+first p a*x+second p a) := by
  simp only [atReal,h.n,h.o,Int.cast_one,Int.cast_zero,h.equation]
  unfold second first
  ring

theorem Branch.positive (h : Branch p a) (x : ℝ) :
    0 < x^2+first p a*x+second p a := by
  linarith [sq_nonneg (2*x+first p a),h.gap]

theorem Branch.irr (h : Branch p a) : Irrational a := by
  have hi : IsIntegral ℤ a := by
    refine ⟨X^3 + C p.m*X^2 + C p.l*X + C p.k, ?_, ?_⟩
    · apply monic_of_natDegree_le_of_coeff_eq_one 3
      · compute_degree!
      · compute_degree!
    · have he := h.root
      simp only [atReal,h.n,h.o,Int.cast_one,Int.cast_zero] at he
      simp only [eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C]
      linear_combination he
  intro he
  obtain ⟨z,rfl⟩ := hi.mem_range_ratCast_iff.mp he
  obtain ⟨hz,hz'⟩ := h.bounds
  have : 0 < z := by exact_mod_cast hz
  have : z < 1 := by exact_mod_cast hz'
  omega

end Tables
end Letac.Rolls
