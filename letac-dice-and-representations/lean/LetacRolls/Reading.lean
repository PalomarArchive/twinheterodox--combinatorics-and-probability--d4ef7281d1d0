module

public import LetacRolls.TableRule

@[expose] public section
noncomputable section
namespace Letac.Rolls
open Expr

namespace Tables
variable {p q g u v : Expr} {a : ℝ}

theorem raw_iff :
    p ∈ extracted g ↔ g ≠ zero ∧ ∃ a, Branch p a ∧ atReal a g = 0 := by
  by_cases h₀ : g=zero
  · simp [extracted,h₀]
  simp only [extracted,ite_eq_right h₀,List.mem_filter,Bool.and_eq_true,criterion]
  constructor
  · rintro ⟨_,⟨a,h⟩,hd⟩
    exact ⟨h₀,a,h,h.law.test.mp hd⟩
  rintro ⟨_,a,h,he⟩
  exact ⟨(List.mem_filter.mp (h.law.factor_mem he h₀)).1, ⟨a,h⟩, h.law.test.mpr he⟩

theorem Branch.reduce (h : Branch p a) (q : Expr) :
    atReal a (quadratic (reduced p q)) = atReal a q := by
  have he : quadratic (reduced p q) = q.minus (p.factor q) := by
    simp only [reduced,coeffs,quadratic,factor,h.o,ite_true,minus,scale,plus,times,h.n]
    congr 1 <;> ring
  rw [he,minus_at,factor,ite_eq_left h.o]
  simp [times_at _ _ h.o,h.root]

theorem Branch.equal (h : Branch p a)
    (un : u.n=0) (uo : u.o=0) (vn : v.n=0) (vo : v.o=0) :
    atReal a u = atReal a v ↔ u=v := by
  refine ⟨fun h' ↦ ?_,fun e ↦ by rw [e]⟩
  have he := h.law.unique (q:=u.minus v) (by rw [minus_at,h',sub_self])
    (by simp [minus,uo,vo]) (by simp [minus,un,vn])
  cases u; cases v
  simpa [minus,zero,sub_eq_zero] using he

theorem Branch.accept (h : Branch p a) (c d : Expr) :
    valid p c d = true ↔
    atReal a c ∈ Set.Ioo (0:ℝ) 1 ∧ atReal a d ∈ Set.Ioo (0:ℝ) 1 ∧
    atReal a c ≠ 1-a ∧ atReal a d ≠ 1-a ∧ atReal a c ≠ atReal a d := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,ne_eq,
    ← h.equal (u:=quadratic (reduced p c)) (v:=comp) rfl rfl rfl rfl,
    ← h.equal (u:=quadratic (reduced p d)) (v:=comp) rfl rfl rfl rfl,
    ← h.equal (u:=quadratic (reduced p c)) (v:=quadratic (reduced p d)) rfl rfl rfl rfl,
    h.inside_iff (q:=quadratic (reduced p c)) rfl rfl,
    h.inside_iff (q:=quadratic (reduced p d)) rfl rfl,
    h.reduce,comp_at]
  tauto

end Tables
end Letac.Rolls
