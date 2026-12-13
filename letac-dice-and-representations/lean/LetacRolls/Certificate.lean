module

public import LetacRolls.Crossing

@[expose] public section
namespace Letac.Rolls
open Finset
open scoped Classical

def reward (i : ℕ) (r : Row) := if i=8 then linked r 1 4 else r.contains i

def testScore (d : Expr) (rows : List Row) (w : Score) (i : ℕ) :=
  (i == 8 || (cells d).contains i) &&
  rows.all (fun r ↦ decide (0 ≤ w.total r) && (!reward i r || decide (0 < w.total r))) &&
  (compatible rows).scan w.exchanged (cells d) []

def scoreOf (u : ℕ → ℤ) (v : ℕ → ℕ → ℤ) : Score where
  single := u
  pair x y := v (min x y) (max x y)
  symm x y := by rw [min_comm,max_comm]

variable {A B : Die} {a : ℝ} {c d p : Expr} {w : Score}

theorem Small.first_pair (s : Small A B a) (c : Expr) :
    ∃ k ∈ sums A B, linked (types (cell A B a c) (pairs A B k)) 1 4 = true := by
  have ha : base A ∈ A.labels := min'_mem ..
  have hb : base B ∈ B.labels := min'_mem ..
  have hu : base A ∉ A.light := (s.eq.maximal (least A B)).1
  have hv : base B ∉ B.light := (s.eq.maximal (least A B)).2
  have hx := (mem_filter.mp s.lightA).1
  have hy := (mem_filter.mp s.lightB).1
  have he : s.firstA - base A = s.firstB - base B := s.eq.first_light s.ha s.hb
  let k := base A + s.firstB
  have h₁ : (base A,s.firstB) ∈ pairs A B k := mem_pairs.mpr ⟨ha,hy,rfl⟩
  have h₂ : (s.firstA,base B) ∈ pairs A B k := mem_pairs.mpr ⟨hx,hb,by unfold k;omega⟩
  refine ⟨k,valid_sum ha hy,?_⟩
  rw [linked,ite_eq_right (by decide : (1:ℕ)≠4),Bool.and_eq_true,
    List.contains_iff_mem,List.contains_iff_mem]
  exact ⟨mem_types.mpr ⟨_,h₁,by simp [cell,col,hu,s.lightB,s.complementary]⟩,
    mem_types.mpr ⟨_,h₂,by simp [cell,col,hv,s.lightA]⟩⟩

theorem Alphabet.rewarded (t : Alphabet B a c d) (s : Small A B a) (i : ℕ)
    (hi : i=8 ∨ i ∈ cells d) :
    ∃ k ∈ sums A B, reward i (types (cell A B a c) (pairs A B k)) = true := by
  by_cases hn : i=8
  · simpa [hn,reward] using s.first_pair c
  obtain ⟨x,hx,y,hy,he⟩ := t.all_cells s (hi.resolve_left hn)
  refine ⟨_,valid_sum hx hy,?_⟩
  rw [reward,ite_eq_right hn,List.contains_iff_mem]
  exact mem_types.mpr ⟨(x,y),mem_pairs.mpr ⟨hx,hy,rfl⟩,he⟩

theorem Alphabet.impossible (t : Alphabet B a c d) (s : Small A B a)
    {rs : List Row} (valid : Listed A B a c rs) (i : ℕ) (hw : testScore d rs w i) : False := by
  simp only [testScore,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem,
    List.all_eq_true,decide_eq_true_eq] at hw
  have total := t.upper s valid (w:=w) hw.2
  obtain ⟨k,hk,hp⟩ := t.rewarded s i hw.1.1
  apply (not_lt_of_ge total)
  apply sum_pos' (fun j hj ↦ (hw.1.2 _ (valid (in_sums hj))).1)
  have he := (hw.1.2 _ (valid (in_sums hk))).2
  exact ⟨k,hk,he.resolve_left (by simp [hp])⟩

end Letac.Rolls
