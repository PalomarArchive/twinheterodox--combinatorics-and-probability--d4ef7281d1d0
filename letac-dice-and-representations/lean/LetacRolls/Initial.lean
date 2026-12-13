module

public import LetacRolls.Unrestricted

@[expose] public section
namespace Letac.Rolls
open Finset Expr
open scoped Classical

variable {A B : Die} {a : ℝ} {c d p : Expr} {rs : List Row}

theorem Small.initial (s : Small A B a) (valid : Listed A B a c rs) : initialTest rs = true := by
  rw [initialTest,Bool.and_eq_true,List.any_eq_true,List.any_eq_true]
  refine ⟨⟨_,valid (show (pairs A B (base A+s.second)).Nonempty from ⟨_,s.at_second⟩),
    ?_⟩,?_⟩
  · rw [Bool.and_eq_true,List.contains_iff_mem,decide_eq_true_eq,s.first_products c le_rfl,
      ite_eq_left rfl]
    exact ⟨mem_types.mpr ⟨_,s.at_second,by simp [cell,col,s.lightA,s.lightB,s.complementary]⟩,rfl⟩
  let S := B.light.filter (fun j ↦ B.weight j ≠ 1-a)
  have hs : S.Nonempty := by
    obtain ⟨j,hj,he,_⟩ := s.new_by_second
    exact ⟨_,mem_filter.mpr ⟨hj,he⟩⟩
  let y := S.min' hs
  have hm : y ∈ S := min'_mem ..
  obtain ⟨hy,he⟩ := mem_filter.mp hm
  have le : y ≤ s.second := by
    obtain ⟨j,hj,he,h⟩ := s.new_by_second
    exact (S.min'_le _ (mem_filter.mpr ⟨hj,he⟩)).trans h
  have hp : (base A,y) ∈ pairs A B (base A+y) :=
    mem_pairs.mpr ⟨min'_mem _ A.nonempty,(mem_filter.mp hy).1,rfl⟩
  refine ⟨_,valid (show (pairs A B (base A+y)).Nonempty from ⟨_,hp⟩),?_⟩
  rw [Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,decide_eq_true_eq,List.contains_iff_mem]
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [s.first_products c le]
    split <;> decide
  swap
  · rw [s.first_products c le]
    by_cases e : y=s.second
    · rw [e]
      exact Or.inr (mem_types.mpr ⟨_,s.at_second,by simp [cell,col,s.lightA,s.lightB,s.complementary]⟩)
    exact Or.inl (ite_eq_right e)
  rw [sum_types,sum_eq_single_of_mem _ hp]
  · rw [new_count,ite_eq_left ⟨hy,he⟩]
  rintro ⟨i,j⟩ ht hn
  rw [new_count]
  apply ite_eq_right
  intro hl
  have hj : y ≤ j := S.min'_le _ (mem_filter.mpr hl)
  have ht' := mem_pairs.mp ht
  have hi : base A ≤ i := A.labels.min'_le _ ht'.1
  exact hn (Prod.ext (by dsimp;omega) (by dsimp;omega))

def excluded (p c d : Expr) :=
  ∀ {A B : Die} {a : ℝ}, Small A B a → Alphabet B a c d → Law a p → False

def acceptable (d : Expr) (rs : List Row) :=
  (coversAll d rs && initialTest rs) = false ∨ ∃ w i, testScore d rs w i = true

theorem exclusion (b : Grading) (hb : b.positive p c d) (ha : acceptable d (unrestricted b c d p)) :
    excluded p c d := by
  intro A B a s t h
  have hl : Listed A B a c (unrestricted b c d p) := t.arbitrary s h hb
  rcases ha with he|⟨w,i,hw⟩
  · rw [t.covered s hl,s.initial hl] at he
    contradiction
  exact t.impossible s hl i hw

end Letac.Rolls
