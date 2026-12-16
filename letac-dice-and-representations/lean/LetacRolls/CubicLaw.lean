module

public import LetacRolls.OneRoot

@[expose] public section
noncomputable section
namespace Letac.Rolls
open Expr

namespace Tables
variable {a : ℝ} {p : Expr}

theorem Branch.linear (h : Branch p a) (r s : ℚ)
    (he : (r:ℝ)+s*a=0) : (r:ℝ)=0 ∧ (s:ℝ)=0 := by
  by_cases hz : (s:ℝ) = 0
  · exact ⟨by simpa [hz] using he,hz⟩
  exfalso
  apply h.irr.ne_rat (-r/s)
  push_cast
  apply (eq_div_iff hz).mpr
  linarith

/-- A rational quadratic relation would leave a rational linear factor. -/
theorem Branch.law (h : Branch p a) : Law a p := by
  refine ⟨Or.inl ⟨h.o,h.n⟩, h.root, ?_, h.bounds⟩
  intro r s t he
  by_cases ht : (t:ℝ)=0
  · obtain ⟨e,f⟩ := h.linear r s (by simpa [ht] using he)
    exact ⟨by exact_mod_cast e,by exact_mod_cast f,by exact_mod_cast ht⟩
  have hp := h.root
  simp only [atReal,h.n,h.o,Int.cast_one,Int.cast_zero] at hp
  have hx := h.linear (t^2*p.k-(p.m*t-s)*r) (t^2*p.l-t*r-(p.m*t-s)*s) (by
    push_cast
    linear_combination (t:ℝ)^2*hp - (t*a+p.m*t-s)*he)
  push_cast at hx
  let y : ℝ := (s:ℝ)/t-p.m
  have hy : atReal y p = 0 := by
    simp only [atReal,h.n,h.o,Int.cast_one,Int.cast_zero,zero_mul,add_zero,y]
    field_simp
    linear_combination (t:ℝ)*hx.1 + (s-p.m*t)*hx.2
  rw [h.split] at hy
  have hya := sub_eq_zero.mp ((mul_eq_zero.mp hy).resolve_right (h.positive y).ne')
  exact (h.irr.ne_rat (s/t-p.m) (by push_cast; exact hya.symm)).elim

def good (p : Expr) := decide
    (p.o=0 ∧ p.n=1 ∧ disc p<0 ∧ p.k<0 ∧ 0<p.k+p.l+p.m+1)

theorem criterion : good p = true ↔ ∃ a, Branch p a := by
  rw [good,decide_eq_true_eq]
  constructor
  · rintro ⟨ho,hn,hd,hk,hp⟩
    have hc : Continuous (fun x ↦ atReal x p) := by unfold atReal; fun_prop
    have hl : atReal 0 p < 0 := by simpa [atReal] using (show (p.k:ℝ)<0 by exact_mod_cast hk)
    have hr : 0 < atReal 1 p := by
      simp [atReal,ho,hn]
      exact_mod_cast hp
    obtain ⟨a,ha,hz⟩ := intermediate_value_Ioo (show (0:ℝ) ≤ 1 by norm_num)
      hc.continuousOn (show (0:ℝ) ∈ Set.Ioo (atReal 0 p) (atReal 1 p) from ⟨hl,hr⟩)
    exact ⟨a,hn,ho,hd,hz,ha⟩
  rintro ⟨a,h⟩
  have hl : atReal 0 p < 0 := by
    rw [h.split]
    exact mul_neg_of_neg_of_pos (sub_neg.mpr h.bounds.1) (h.positive _)
  have hr : 0 < atReal 1 p := by
    rw [h.split]
    exact mul_pos (sub_pos.mpr h.bounds.2) (h.positive _)
  simp [atReal,h.o,h.n] at hl hr
  exact ⟨h.o,h.n,h.negative,by exact_mod_cast hl,by exact_mod_cast hr⟩

end Tables
end Letac.Rolls
