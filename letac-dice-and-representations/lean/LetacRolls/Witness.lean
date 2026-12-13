module

public import LetacRolls.Cells

@[expose] public section
noncomputable section
namespace Letac.Rolls
open Finset Expr
open scoped Classical
variable {A B : Die} {a : ℝ} {c d : Expr}

namespace Alphabet
variable (t : Alphabet B a c d)
include t

theorem all_columns (s : Small A B a) {u : ℕ} (hu : u ∈ columns d) :
    ∃ j ∈ B.labels, col B a c j = u := by
  have mem : u=0 ∨ u=1 ∨ u=2 ∨ u=3 ∧ d ≠ zero := by
    unfold columns at hu
    split at hu <;> simp at hu <;> tauto
  rcases mem with rfl|rfl|rfl|⟨rfl,hd⟩
  · have hm : base B ∈ B.labels := min'_mem ..
    have hn : base B ∉ B.light := (s.eq.maximal (least A B)).2
    exact ⟨_,hm,by simp [col,hn]⟩
  · exact ⟨_,(mem_filter.mp s.lightB).1,by simp [col,s.lightB,s.complementary]⟩
  · obtain ⟨j,hj,he⟩ := mem_image.mp t.newC
    exact ⟨j,(mem_filter.mp hj).1,by simp [col,hj,he,t.neC]⟩
  obtain ⟨hm,hb,hc⟩ := t.newD hd
  obtain ⟨j,hj,he⟩ := mem_image.mp hm
  exact ⟨j,(mem_filter.mp hj).1,by simp [col,hj,he,hb,hc]⟩

theorem all_cells (s : Small A B a) {u : ℕ} (hu : u ∈ cells d) :
    ∃ i ∈ A.labels, ∃ j ∈ B.labels, cell A B a c (i,j) = u := by
  rcases List.mem_append.mp hu with h|h
  · obtain ⟨j,hj,he⟩ := t.all_columns s h
    have hm : base A ∈ A.labels := min'_mem ..
    have hn : base A ∉ A.light := (s.eq.maximal (least A B)).1
    exact ⟨_,hm,_,hj,by simp [cell,hn,he]⟩
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
  obtain ⟨j,hj,he⟩ := t.all_columns s hv
  exact ⟨_,(mem_filter.mp s.lightA).1,_,hj,by simp [cell,he,s.lightA]⟩

end Alphabet

def topCoeff (d w : Expr) := if d.n=0 then w.n else w.o

def marked (c d : Expr) (u : ℕ) := decide (topCoeff d (entry c d u) ≠ 0)

def significant (c d : Expr) (u : ℕ) :=
  (if d.n=0 then (column c d u).m else (column c d u).n) ≠ 0

theorem Alphabet.marked_iff (t : Alphabet B a c d) (A : Die) (i j : ℤ) :
    marked c d (cell A B a c (i,j)) = true ↔ i ∈ A.light ∧ significant c d (col B a c j) := by
  have hl := col_lt B a c j
  by_cases hi : i ∈ A.light
  · simp only [marked,cell,hi,ite_true,entry,ite_eq_right (show ¬4+col B a c j < 4 by omega),
      Nat.add_sub_cancel_left,topCoeff,times,significant,decide_eq_true_eq,true_and]
  simp only [marked,cell,hi,ite_false,zero_add,entry,hl,ite_true,topCoeff,
    t.column_zero _ hl,decide_eq_true_eq,false_and]
  generalize col B a c j = k at *
  interval_cases k <;> simp [column,comp,unit,t.no_top.1]

theorem Alphabet.some_mark (t : Alphabet B a c d) (s : Small A B a) :
    ∃ j ∈ B.labels, significant c d (col B a c j) := by
  suffices h : ∃ u ∈ columns d, significant c d u by
    obtain ⟨u,hu,he⟩ := h
    obtain ⟨j,hj,hc⟩ := t.all_columns s hu
    exact ⟨j,hj,by rwa [hc]⟩
  by_cases h : d.n = 0 ∧ c.m ≠ 0
  · exact ⟨2,by unfold columns;split <;> simp,by simp [significant,column,h.1,h.2]⟩
  have ne : d ≠ zero := by
    intro e
    have hh := t.nonlinear s
    simp [e,zero] at hh h
    contradiction
  refine ⟨3,by simp [columns,ne],?_⟩
  have hh := t.nonlinear s
  simp only [significant,column]
  split <;> tauto

end Letac.Rolls
