module

public import LetacRolls.Certificate

@[expose] public section
namespace Letac.Rolls
open Expr

def thirds := (options prior Expr.initial).eraseDups.filter
  (fun c ↦ decide (c≠zero ∧ c≠unit ∧ c≠comp))

def fourths (c : Expr) :=
  (zero :: (options (later c) (later c)).eraseDups).filter
    (fun d ↦ decide (d≠unit ∧ d≠comp ∧ d≠c ∧ (c.m≠0 ∨ d.m≠0 ∨ d.n≠0)))

def shortlist (c d : Expr) :=
  (seeds c d).eraseDups.filter (fun p ↦ distinct c d p && coversAll d (sumRows c d p))

def specialC : Expr := ⟨1,-1,1,0,0⟩
def specialD : Expr := ⟨0,1,-1,0,0⟩
def specialP : Expr := ⟨-1,2,-1,1,0⟩

def special (c d p : Expr) := c=specialC ∧ d=specialD ∧ p=specialP
def handled (c d p : Expr) := special c d p ∨ ∃ w i, testScore d (sumRows c d p) w i = true
def settled (c d : Expr) := ∀ p ∈ shortlist c d, handled c d p
def complete (c : Expr) := ∀ d ∈ fourths c, settled c d

def each (P : Expr → Prop) : List Expr → Prop
  | [] => True
  | x::xs => P x ∧ each P xs

theorem byList {P : Expr → Prop} {xs : List Expr} (ys : List Expr)
    (h : xs.all (fun x ↦ ys.contains x) = true) (he : each P ys) : ∀ x ∈ xs, P x := by
  intro x hx
  have hm := List.contains_iff_mem.mp (List.all_eq_true.mp h x hx)
  clear hx h
  induction ys with
  | nil => simp at hm
  | cons y ys ih =>
    rcases List.mem_cons.mp hm with rfl|ht
    · exact he.1
    exact ih he.2 ht

variable {A B : Die} {a : ℝ} {c d p : Expr}

theorem Alphabet.dispatch (t : Alphabet B a c d) (s : Small A B a) (h : Law a p)
    (bound : tight A B) (third : c ∈ options prior Expr.initial)
    (fourth : d=zero ∨ d ∈ options (later c) (later c))
    (all : ∀ c ∈ thirds, complete c) : special c d p := by
  have hc := s.eq.swap.values_range t.newC
  have h₀ : c ≠ zero := by rintro rfl;simp at hc
  have h₁ : c ≠ unit := by rintro rfl;simp at hc
  have h₂ : c ≠ comp := by intro he;exact t.neC (by rw [he,comp_at])
  have ht : c ∈ thirds := List.mem_filter.mpr
    ⟨List.mem_eraseDups.mpr third,decide_eq_true ⟨h₀,h₁,h₂⟩⟩
  have hf : d ∈ fourths c := by
    refine List.mem_filter.mpr ⟨List.mem_cons.mpr (fourth.imp_right List.mem_eraseDups.mpr),
      decide_eq_true ?_⟩
    have hn := t.nonlinear s
    by_cases he : d=zero
    · exact ⟨by rw [he];decide,by rw [he];decide,by rw [he];exact h₀.symm,hn⟩
    obtain ⟨hm,hb,hd⟩ := t.newD he
    have hi := (s.eq.swap.values_range hm).2
    exact ⟨by rintro rfl;simp at hi,by rintro rfl;simp at hb,by rintro rfl;contradiction,hn⟩
  have hp : p ∈ shortlist c d := List.mem_filter.mpr ⟨List.mem_eraseDups.mpr (t.force s h bound),
    by simp only [t.distinct s h,t.covered s (t.valid s h bound),Bool.and_self]⟩
  rcases all c ht d hf p hp with hs|⟨w,i,hw⟩
  · exact hs
  exact (t.impossible s (t.valid s h bound) i hw).elim

end Letac.Rolls
