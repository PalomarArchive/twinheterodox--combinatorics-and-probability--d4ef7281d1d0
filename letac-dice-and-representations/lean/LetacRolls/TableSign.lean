module

public import LetacRolls.CubicLaw

@[expose] public section
noncomputable section
namespace Letac.Rolls
open Expr

namespace Tables
variable {p q : Expr} {a : ℝ}

def norm3 (p q : Expr) : ℤ :=
  let x := q.k
  let y := q.l
  let z := q.m
  x*(x^2-p.m*x*y+(p.m^2-2*p.l)*x*z+p.l*y^2+(3*p.k-p.m*p.l)*y*z+
     (p.l^2-2*p.m*p.k)*z^2)-p.k*(y^3-p.m*y^2*z+p.l*y*z^2-p.k*z^3)

def conjugates (p q : Expr) (a : ℝ) :=
  let x := q.k-q.m*second p a
  let y := q.l-q.m*first p a
  x^2-first p a*x*y+second p a*y^2

theorem Branch.norm (h : Branch p a) (hn : q.n=0) (ho : q.o=0) :
    (norm3 p q : ℝ) = atReal a q * conjugates p q a := by
  simp only [norm3,atReal,hn,ho,conjugates]
  push_cast
  rw [h.equation]
  unfold second first
  ring

theorem Branch.strict (h : Branch p a) (hn : q.n=0) (ho : q.o=0)
    (hz : atReal a q ≠ 0) : 0 < conjugates p q a := by
  let x := q.k-q.m*second p a
  let y := q.l-q.m*first p a
  change 0 < x^2-first p a*x*y+second p a*y^2
  by_cases hy : y=0
  · have he := h.linear (q.l-q.m*p.m) (-q.m) (by
      push_cast
      unfold y first at hy
      linear_combination hy)
    push_cast at he
    have hm : (q.m:ℝ) = 0 := by linarith [he.2]
    have hl : (q.l:ℝ) = 0 := by simpa [hm] using he.1
    have hk : x ≠ 0 := by simpa [x,atReal,hn,ho,hm,hl] using hz
    simpa [hy] using sq_pos_of_ne_zero hk
  have hp := mul_pos h.gap (sq_pos_of_ne_zero hy)
  linarith [sq_nonneg (2*x-first p a*y)]

theorem Branch.testSign (h : Branch p a) (hn : q.n=0) (ho : q.o=0) :
    0 < norm3 p q ↔ 0 < atReal a q := by
  rw [← Int.cast_pos (R:=ℝ), h.norm hn ho]
  by_cases he : atReal a q = 0
  · simp [he]
  exact mul_pos_iff_of_pos_right (h.strict hn ho he)

def inside (p q : Expr) := decide (0 < norm3 p q ∧ 0 < norm3 p (unit.minus q))

theorem Branch.inside_iff (h : Branch p a) (hn : q.n=0) (ho : q.o=0) :
    inside p q = true ↔ atReal a q ∈ Set.Ioo (0:ℝ) 1 := by
  rw [inside,decide_eq_true_eq,h.testSign hn ho,h.testSign (q:=unit.minus q)
    (by simp [unit,minus,hn]) (by simp [unit,minus,ho]),minus_at,unit_at,sub_pos]
  rfl

end Tables
end Letac.Rolls
