module

public import LetacRolls.Lists

@[expose] public section
namespace Letac.Rolls
open Finset Expr
open scoped Classical

def weightAt (c d : Expr) (i : ℕ) := topCoeff d (entry c d i)

theorem top_sum (c d : Expr) (r : Row) :
    topCoeff d (expression c d r) = (r.map (weightAt c d)).sum := by
  induction r with
  | nil => simp [expression,topCoeff,zero]
  | cons i r ih =>
    rw [expression,List.map_cons,List.sum_cons,← ih]
    simp only [weightAt,topCoeff,plus]
    split <;> rfl

def once (c d : Expr) (r : Row) :=
  decide ((r.map (fun i ↦ if marked c d i then 1 else (0:ℕ))).sum = 1)

def seeds (c d : Expr) :=
  ((short (cells d)).filter (fun r ↦ standard r && once c d r)).flatMap (fun r ↦ factors (residual c d r))

variable {A B : Die} {a : ℝ} {c d p : Expr}

theorem Alphabet.force (t : Alphabet B a c d) (s : Small A B a) (h : Law a p) (bound : tight A B) :
    p ∈ seeds c d := by
  let S := B.labels.filter (fun j ↦ significant c d (col B a c j))
  have hs : S.Nonempty := by
    obtain ⟨j,hj,he⟩ := t.some_mark s
    exact ⟨_,mem_filter.mpr ⟨hj,he⟩⟩
  let y := S.min' hs
  have hy : y ∈ S := min'_mem ..
  let k := s.firstA + y
  have hp : (s.firstA,y) ∈ pairs A B k := mem_pairs.mpr
    ⟨(mem_filter.mp s.lightA).1,(mem_filter.mp hy).1,rfl⟩
  let f := cell A B a c
  let r := types f (pairs A B k)
  have hm : marked c d (f (s.firstA,y)) = true :=
    (t.marked_iff A _ _).mpr ⟨s.lightA,(mem_filter.mp hy).2⟩
  have other (u) (hu : u ∈ pairs A B k) (hne : u ≠ (s.firstA,y)) : marked c d (f u) = false := by
    rcases u with ⟨i,j⟩
    by_contra! he
    obtain ⟨hi,hj⟩ := (t.marked_iff A i j).mp (Bool.eq_true_of_not_eq_false he)
    have ha : s.firstA ≤ i := A.light.min'_le _ hi
    have hb : y ≤ j := S.min'_le _ (mem_filter.mpr ⟨(mem_pairs.mp hu).2.1,hj⟩)
    have eq : i+j = s.firstA+y := (mem_pairs.mp hu).2.2
    exact hne (Prod.ext (by dsimp;omega) (by dsimp;omega))
  obtain ⟨hr,hd⟩ := List.mem_filter.mp (t.valid s h bound (show (pairs A B k).Nonempty from ⟨_,hp⟩))
  rw [Bool.and_eq_true] at hd
  apply List.mem_flatMap.mpr
  refine ⟨r,List.mem_filter.mpr ⟨hr,?_⟩,h.factor_mem (h.test.mp hd.2) ?_⟩
  · rw [Bool.and_eq_true]
    refine ⟨hd.1,?_⟩
    unfold once r
    rw [decide_eq_true_eq,sum_types,sum_eq_single_of_mem _ hp]
    · simp [hm]
    intro u hu hn
    simp [other u hu hn]
  have ht : topCoeff d (expression c d r) ≠ 0 := by
    rw [top_sum,sum_types,sum_eq_single_of_mem _ hp]
    · exact of_decide_eq_true hm
    intro u hu hn
    simpa [marked,weightAt] using other u hu hn
  intro hz
  have hh := congrArg (topCoeff d) hz
  simp only [residual,minus,unit,zero,topCoeff] at hh ht
  split at hh <;> simp_all only [ite_true,ite_false,zero_sub,neg_eq_zero]

end Letac.Rolls
