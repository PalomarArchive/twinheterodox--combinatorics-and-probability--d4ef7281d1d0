module

public import LetacRolls.Factors

@[expose] public section
namespace Letac.Rolls
open Finset Expr
open scoped Classical

def columns (d : Expr) : List ℕ := if d=zero then [0,1,2] else [0,1,2,3]

def cells (d : Expr) := columns d ++ (columns d).map (4+·)

def column (c d : Expr) : ℕ → Expr
  | 0 => unit
  | 1 => comp
  | 2 => c
  | _ => d

def entry (c d : Expr) (i : ℕ) :=
  if i < 4 then column c d i else (column c d (i-4)).times

def crossCell (i j : ℕ) : ℕ := (if i < 4 then 0 else 4) + j%4

noncomputable def col (B : Die) (a : ℝ) (c : Expr) (j : ℤ) : ℕ :=
  if j ∈ B.light then
    if B.weight j = 1-a then 1 else if B.weight j = atReal a c then 2 else 3
  else 0

noncomputable def cell (A B : Die) (a : ℝ) (c : Expr) (t : ℤ × ℤ) :=
  (if t.1 ∈ A.light then 4 else 0) + col B a c t.2

variable {A B : Die} {a : ℝ} {c d : Expr} {i j : ℤ}

theorem col_lt (B : Die) (a : ℝ) (c : Expr) (j : ℤ) : col B a c j < 4 := by
  unfold col
  split_ifs <;> decide

theorem cross_cell (A B : Die) (a : ℝ) (c : Expr) (p q : ℤ × ℤ) :
    crossCell (cell A B a c p) (cell A B a c q) = cell A B a c (p.1,q.2) := by
  have := col_lt B a c p.2
  have := col_lt B a c q.2
  simp only [cell,crossCell]
  split_ifs <;> omega

namespace Alphabet
variable (t : Alphabet B a c d)

include t
theorem column_at (s : Small A B a) (hj : j ∈ B.labels) :
    col B a c j ∈ columns d ∧ atReal a (column c d (col B a c j)) = B.weight j := by
  by_cases hl : j ∈ B.light
  · rcases t.covers j hl with h|h|⟨hne,h⟩
    · simp [col,hl,h,column,columns];split <;> simp
    · simp [col,hl,h,t.neC,column,columns];split <;> simp
    obtain ⟨_,hb,hc⟩ := t.newD hne
    simp [col,hl,h,hb,hc,column,columns,hne]
  simp [col,hl,s.eq.swap.unit hj hl,column,columns];split <;> simp

theorem column_zero (k : ℕ) (hk : k < 4) : (column c d k).o=0 := by
  interval_cases k <;> simp [column,unit,comp,t.no_top.2.1,t.no_top.2.2]

theorem entry_at (s : Small A B a) (hi : i ∈ A.labels) (hj : j ∈ B.labels) :
    cell A B a c (i,j) ∈ cells d ∧ atReal a (entry c d (cell A B a c (i,j))) =
      A.weight i*B.weight j := by
  have ⟨hm,he⟩ := t.column_at s hj
  have lt := col_lt B a c j
  by_cases hl : i ∈ A.light
  · simp only [cell,hl,ite_true,cells,List.mem_append]
    refine ⟨Or.inr (List.mem_map.mpr ⟨_,hm,rfl⟩),?_⟩
    rw [entry,ite_eq_right (by omega),Nat.add_sub_cancel_left,
      times_at a _ (t.column_zero _ lt),he,s.value _ hl]
  simp only [cell,hl,ite_false,zero_add,cells,List.mem_append]
  exact ⟨Or.inl hm,by rw [entry,ite_eq_left lt,he,s.eq.unit hi hl,one_mul]⟩

end Alphabet
end Letac.Rolls
