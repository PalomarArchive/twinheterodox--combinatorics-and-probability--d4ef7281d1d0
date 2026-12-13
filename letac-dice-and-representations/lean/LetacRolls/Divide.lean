module

public import LetacRolls.Minimal

@[expose] public section
namespace Letac.Rolls
open Expr

def Expr.scale (t : ℤ) (p : Expr) : Expr :=
  ⟨t*p.k,t*p.l,t*p.m,t*p.n,t*p.o⟩

def Expr.factor (p q : Expr) : Expr :=
  if p.o=0 then (p.times.scale q.o).plus (p.scale (q.n-q.o*p.m)) else p.scale q.o

/-- Only elementary integer comparisons are used to test a row. -/
def divides (p q : Expr) : Bool := decide (q=p.factor q)

variable {a : ℝ} {p q : Expr}

@[simp] theorem scale_at (t : ℤ) : atReal a (p.scale t) = t*atReal a p := by
  simp only [atReal,scale,Int.cast_mul]
  ring

theorem Law.unique (h : Law a p) (he : atReal a q = 0) (ho : q.o=0)
    (hn : p.o=0 → q.n=0) : q=zero := by
  have hh : q.k=0 ∧ q.l=0 ∧ q.m=0 ∧ q.n=0 := by
    rcases h.shape with hv|hv
    · have ht := hn hv.1
      have hz := h.basis q.k q.l q.m (by simpa [atReal,ho,ht] using he)
      exact ⟨by exact_mod_cast hz.1,by exact_mod_cast hz.2.1,by exact_mod_cast hz.2.2,ht⟩
    exact hv.2 q.k q.l q.m q.n (by simpa [atReal,ho] using he)
  rcases q with ⟨k,l,m,n,o⟩
  simp only at hh ho
  simp [zero,hh.1,hh.2.1,hh.2.2.1,hh.2.2.2,ho]

theorem Law.test (h : Law a p) : divides p q = true ↔ atReal a q = 0 := by
  have hz : atReal a (p.factor q) = 0 := by
    rw [factor]
    split
    · rename_i he
      simp [times_at _ _ he,h.root]
    simp [h.root]
  rw [divides,decide_eq_true_eq]
  refine ⟨fun e ↦ by rw [e];exact hz,fun he ↦ ?_⟩
  have hsub : q.minus (p.factor q) = zero := by
    apply h.unique
    · rw [minus_at,he,hz,sub_zero]
    · rcases h.shape with hv|hv <;> simp [factor,minus,scale,times,plus,hv.1,hv.2]
    · intro h₀
      have h₁ := (h.shape.resolve_right (by simp [h₀])).2
      simp [factor,minus,scale,times,plus,h₀,h₁]
  generalize p.factor q = t at *
  cases q;cases t
  simp only [minus,zero,Expr.mk.injEq,sub_eq_zero] at hsub ⊢
  exact hsub

end Letac.Rolls
