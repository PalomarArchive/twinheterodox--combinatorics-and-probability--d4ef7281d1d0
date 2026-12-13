module

public import LetacRolls.Screen

@[expose] public section
namespace Letac.Rolls
open Finset Expr

/-- A positive integer grading on cell types. It need not approximate the real weights. -/
structure Grading where
  unitCost : ℕ
  linear : ℤ
  quadratic : ℤ
deriving DecidableEq, Repr

namespace Grading
variable (b : Grading) (p : Expr)

def weight (e : Expr) :=
  let r := e.minus (p.factor e)
  (b.unitCost:ℤ)*r.k + b.linear*r.l + b.quadratic*r.m

theorem plus (x y : Expr) : b.weight p (x.plus y) = b.weight p x + b.weight p y := by
  unfold weight
  by_cases h : p.o=0 <;> simp [Expr.plus,minus,factor,times,scale,h] <;> ring

theorem minus (x y : Expr) : b.weight p (x.minus y) = b.weight p x - b.weight p y := by
  unfold weight
  by_cases h : p.o=0 <;> simp [Expr.plus,Expr.minus,factor,times,scale,h] <;> ring

theorem unit : b.weight p Expr.unit = b.unitCost := by
  unfold weight
  by_cases h : p.o=0 <;> simp [Expr.plus,Expr.minus,factor,times,scale,h,Expr.unit]

def cost (c d : Expr) (i : ℕ) := (b.weight p (entry c d i)).toNat

def positive (c d : Expr) := (cells d).all (fun i ↦ decide (0 < b.weight p (entry c d i)))

theorem amount {c d : Expr} (hp : b.positive p c d = true) (r : Row)
    (hm : ∀ i ∈ r, i ∈ cells d) :
    b.weight p (expression c d r) = ((r.map (b.cost p c d)).sum:ℕ) := by
  induction r with
  | nil =>
    by_cases h : p.o=0 <;>
      simp [weight,expression,Expr.zero,Expr.plus,Expr.minus,factor,times,scale,h]
  | cons i r ih =>
    have ht := of_decide_eq_true (List.all_eq_true.mp hp i (hm _ (by simp)))
    rw [expression,b.plus,ih (fun j hj ↦ hm _ (List.mem_cons_of_mem _ hj)),
      List.map_cons,List.sum_cons,Nat.cast_add,cost,Int.toNat_of_nonneg ht.le]

theorem balance {c d : Expr} (hp : b.positive p c d = true) (r : Row)
    (hm : ∀ i ∈ r, i ∈ cells d) (hd : divides p (residual c d r) = true) :
    (r.map (b.cost p c d)).sum = b.unitCost := by
  have he : b.weight p (residual c d r) = 0 := by
    have h := of_decide_eq_true hd
    unfold weight
    simp only [← h,Expr.minus,sub_self,mul_zero,add_zero]
  rw [residual,b.minus,b.unit,b.amount p hp r hm,sub_eq_zero] at he
  exact_mod_cast he.symm

end Grading

def fill (w : ℕ → ℕ) : ℕ → ℕ → Row → List Row
  | 0, k, _ => if k=0 then [[]] else []
  | f+1, k, xs => if k=0 then [[]] else
      xs.flatMap (fun i ↦ if w i ≤ k then
        (fill w f (k-w i) (xs.filter (fun j ↦ decide (i ≤ j)))).map (i::·) else [])

theorem fill_complete (w : ℕ → ℕ) (f k : ℕ) (xs r : Row) (hk : k ≤ f)
    (hw : ∀ i ∈ xs, 0 < w i) (hm : ∀ i ∈ r, i ∈ xs) (hs : r.Pairwise (· ≤ ·))
    (hg : (r.map w).sum=k) : r ∈ fill w f k xs := by
  induction f generalizing k xs r with
  | zero =>
    cases r with
    | nil => simp [fill,show k=0 by omega]
    | cons i r =>
      have := hw i (hm _ (by simp))
      simp only [List.map_cons,List.sum_cons] at hg
      omega
  | succ f ih =>
    cases r with
    | nil => simp at hg; simp [fill,← hg]
    | cons i r =>
      have hi := hm i (by simp)
      have := hw i hi
      simp only [List.map_cons,List.sum_cons] at hg
      rw [fill,ite_eq_right (by omega)]
      apply List.mem_flatMap.mpr
      refine ⟨i,hi,?_⟩
      rw [ite_eq_left (by omega)]
      obtain ⟨hl,ht⟩ := List.pairwise_cons.mp hs
      exact List.mem_map.mpr ⟨r,ih _ _ _ (by omega)
        (fun j hj ↦ hw _ (List.mem_filter.mp hj).1)
        (fun j hj ↦ List.mem_filter.mpr ⟨hm _ (List.mem_cons_of_mem _ hj),
          decide_eq_true (hl _ hj)⟩) ht (by omega),rfl⟩

end Letac.Rolls
