module

public import LetacRolls.Formula

@[expose] public section
noncomputable section
namespace Letac.Rolls.Small
open Finset Expr
open scoped Classical

variable {A B : Die} {a : ℝ} (s : Small A B a) (bound : tight A B)
include s bound

theorem first_choice : ∃ c ∈ options prior Expr.initial,
    atReal a c ∈ B.values ∧ atReal a c ≠ 1-a := by
  let S := B.light.filter (fun j ↦ B.weight j ≠ 1-a)
  have hs : S.Nonempty := by
    obtain ⟨j,hj,he,_⟩ := s.new_by_second
    exact ⟨_,mem_filter.mpr ⟨hj,he⟩⟩
  let y := S.min' hs
  obtain ⟨hy,he⟩ := mem_filter.mp (show y ∈ S from min'_mem ..)
  have le : y ≤ s.second := by
    obtain ⟨j,hj,he,h⟩ := s.new_by_second
    exact (S.min'_le _ (mem_filter.mpr ⟨hj,he⟩)).trans h
  have sub (x) (hx : allowed a Expr.initial x) : allowed a prior x := by
    obtain ⟨p,hp,hp'⟩ := hx
    exact ⟨p,by simp [Expr.initial,prior] at hp ⊢;tauto,hp'⟩
  have hz : allowed a Expr.initial 0 := ⟨zero,by simp [Expr.initial],by simp⟩
  suffices H : ∃ u v, allowed a prior u ∧ allowed a Expr.initial v ∧ B.weight y = 1-u-v by
    obtain ⟨u,v,hu,hv,ht⟩ := H
    obtain ⟨c,hc,hc'⟩ := options_mem a hu hv ht
    exact ⟨c,hc,hc' ▸ mem_image_of_mem _ hy,by rwa [hc']⟩
  apply s.discover bound hy _ _ (sub _ hz) hz sub
  intro i hi j hj hlt eq h
  by_cases hl : j ∈ B.light
  · have hw : B.weight j = 1-a := by
      by_contra hne
      exact hlt.not_ge (S.min'_le _ (mem_filter.mpr ⟨hl,hne⟩))
    by_cases hm : i ∈ A.light
    · right
      exact ⟨⟨comp.times,by simp [prior],by rw [times_at _ _ rfl,comp_at,hw,s.value _ hm]⟩,
        s.only_first le (mem_pairs.mpr ⟨hi,hj,eq⟩) hm hl⟩
    exact Or.inl ⟨comp,by simp [Expr.initial],by rw [hw,s.eq.unit hi hm,one_mul,comp_at]⟩
  exact Or.inl ⟨var,by simp [Expr.initial],
    by rw [s.value _ (h.resolve_right hl),s.eq.swap.unit hj hl,mul_one,var_at]⟩

theorem next_choice (c : Expr) (hc : c ∈ options prior Expr.initial)
    (hne : ∃ j ∈ B.light, B.weight j ≠ 1-a ∧ B.weight j ≠ atReal a c) :
    ∃ d ∈ options (later c) (later c),
    atReal a d ∈ B.values ∧ atReal a d ≠ 1-a ∧ atReal a d ≠ atReal a c := by
  let S := B.light.filter (fun j ↦ B.weight j ≠ 1-a ∧ B.weight j ≠ atReal a c)
  have hs : S.Nonempty := by
    obtain ⟨j,hj,hh⟩ := hne
    exact ⟨j,mem_filter.mpr ⟨hj,hh⟩⟩
  let y := S.min' hs
  obtain ⟨hy,he⟩ := mem_filter.mp (show y ∈ S from min'_mem ..)
  have hz : allowed a (later c) 0 := ⟨zero,by simp [later],by simp⟩
  suffices H : ∃ u v, allowed a (later c) u ∧ allowed a (later c) v ∧ B.weight y = 1-u-v by
    obtain ⟨u,v,hu,hv,ht⟩ := H
    obtain ⟨d,hd,hd'⟩ := options_mem a hu hv ht
    exact ⟨d,hd,hd' ▸ mem_image_of_mem _ hy,by rwa [hd']⟩
  apply s.discover bound hy _ _ hz hz (fun _ e ↦ e)
  intro i hi j hj hlt _ h
  left
  by_cases hl : j ∈ B.light
  · have hw : B.weight j = 1-a ∨ B.weight j = atReal a c := by
      by_contra! hne
      exact hlt.not_ge (S.min'_le _ (mem_filter.mpr ⟨hl,hne⟩))
    obtain ⟨p,hp,hp',ho⟩ : ∃ p : Expr, p ∈ [comp,c] ∧ atReal a p = B.weight j ∧ p.o=0 := by
      rcases hw with h|h
      · exact ⟨comp,by simp,by rw [h,comp_at],rfl⟩
      exact ⟨c,by simp,h.symm,(Expr.small _ hc).1⟩
    by_cases hm : i ∈ A.light
    · exact ⟨p.times,by simp at hp;rcases hp with rfl|rfl <;> simp [later],
        by rw [times_at _ _ ho,hp',s.value _ hm]⟩
    exact ⟨p,by simp at hp;rcases hp with rfl|rfl <;> simp [later],
      by rw [s.eq.unit hi hm,one_mul,hp']⟩
  exact ⟨var,by simp [later],by rw [s.value _ (h.resolve_right hl),
    s.eq.swap.unit hj hl,mul_one,var_at]⟩

end Letac.Rolls.Small
