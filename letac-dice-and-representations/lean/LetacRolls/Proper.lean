module

public import LetacRolls.Divide

@[expose] public section
namespace Letac.Rolls
open Expr

def proper (p : Expr) := decide (p.k ≠ 0 ∧ p.k+p.l+p.m+p.n+p.o ≠ 0 ∧
  p ≠ ⟨1,-1,1,-1,1⟩)

variable {a : ℝ} {p : Expr}

theorem Law.nonzero (h : Law a p) : p.k ≠ 0 := by
  intro hk
  have hp := h.root
  let q : Expr := ⟨p.l,p.m,p.n,p.o,0⟩
  have he : a * atReal a q = 0 := by
    simp only [atReal,q,hk,Int.cast_zero] at hp ⊢
    linear_combination hp
  have hz := h.unique ((mul_eq_zero.mp he).resolve_left h.bounds.1.ne') rfl (fun e ↦ e)
  simp only [q,zero,Expr.mk.injEq] at hz
  rcases h.shape with hs|hs <;> omega

theorem Law.proper (h : Law a p) : Rolls.proper p = true := by
  rw [Rolls.proper,decide_eq_true_eq]
  refine ⟨h.nonzero,?_,?_⟩
  · intro hn
    have hp := h.root
    let q : Expr := ⟨p.l+p.m+p.n+p.o,p.m+p.n+p.o,p.n+p.o,p.o,0⟩
    have he : (a-1)*atReal a q=0 := by
      have hh : (p.k:ℝ)+p.l+p.m+p.n+p.o=0 := by exact_mod_cast hn
      simp only [atReal,q,Int.cast_add,Int.cast_zero] at hp ⊢
      linear_combination hp - hh
    have hz := h.unique ((mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr h.bounds.2.ne)) rfl
      (fun e ↦ e)
    simp only [q,zero,Expr.mk.injEq] at hz
    exact h.nonzero (by omega)
  rintro rfl
  have hp := h.root
  norm_num [atReal] at hp
  have h₁ := sub_pos.mpr h.bounds.2
  have h₂ := mul_nonneg (sq_nonneg a) h₁.le
  nlinarith [sq_nonneg (a^2)]

end Letac.Rolls
