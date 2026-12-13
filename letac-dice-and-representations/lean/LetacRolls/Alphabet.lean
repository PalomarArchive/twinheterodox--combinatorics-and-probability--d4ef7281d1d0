module

public import LetacRolls.Choices
public import LetacValues.Partner

@[expose] public section
noncomputable section
namespace Letac.Rolls
open Finset Expr
open scoped Classical

structure Alphabet (B : Die) (a : ℝ) (c d : Expr) : Prop where
  no_top : c.n=0 ∧ c.o=0 ∧ d.o=0
  newC : atReal a c ∈ B.values
  neC : atReal a c ≠ 1-a
  newD : d ≠ zero → atReal a d ∈ B.values ∧ atReal a d ≠ 1-a ∧ atReal a d ≠ atReal a c
  covers : ∀ j ∈ B.light, B.weight j = 1-a ∨ B.weight j = atReal a c ∨
    (d ≠ zero ∧ B.weight j = atReal a d)

variable {A B : Die} {a : ℝ} {c d : Expr}

theorem Small.few_light (s : Small A B a) : B.values.card ≤ 3 := by
  have hs : insert 1 B.values ⊆ (classes B).image (fun x ↦ x/B.p (base B)) := by
    intro w hw
    obtain ⟨i,hi,he⟩ := s.eq.swap.attains hw
    exact mem_image.mpr ⟨_,mem_image_of_mem _ hi,he⟩
  have le := (card_le_card hs).trans (card_image_le.trans s.few)
  rw [card_insert_of_notMem s.eq.swap.ne_one] at le
  omega

theorem Small.alphabet (s : Small A B a) (bound : tight A B) :
    ∃ c d, c ∈ options prior Expr.initial ∧ (d=zero ∨ d ∈ options (later c) (later c)) ∧
    Alphabet B a c d := by
  obtain ⟨c,hc,hm,hn⟩ := s.first_choice bound
  by_cases hd : ∃ j ∈ B.light, B.weight j ≠ 1-a ∧ B.weight j ≠ atReal a c
  · obtain ⟨d,hv,hj,hw,ht⟩ := s.next_choice bound c hc hd
    have pos := (s.eq.swap.values_range hj).1
    have ne : d ≠ zero := by rintro rfl;simp at pos
    have hb : 1-a ∈ B.values := mem_image.mpr ⟨_,s.lightB,s.complementary⟩
    have he : ({atReal a d,atReal a c,1-a}:Finset ℝ) = B.values := by
      apply eq_of_subset_of_card_le (insert_subset hj (insert_subset hm (singleton_subset_iff.mpr hb)))
      simpa [hw,ht,hn] using s.few_light
    refine ⟨c,d,hc,Or.inr hv,⟨(Expr.small _ hc).2,(Expr.small _ hc).1,Expr.less _ _ hc hv⟩,hm,hn,fun _ ↦ ⟨hj,hw,ht⟩,?_⟩
    intro j h
    have hy : B.weight j ∈ B.values := mem_image_of_mem _ h
    rw [← he,mem_insert,mem_insert,mem_singleton] at hy
    tauto
  refine ⟨c,zero,hc,Or.inl rfl,⟨(Expr.small _ hc).2,(Expr.small _ hc).1,rfl⟩,hm,hn,by simp,?_⟩
  intro j h
  by_contra! hh
  exact hd ⟨j,h,hh.1,hh.2.1⟩

theorem Alphabet.nonlinear (t : Alphabet B a c d) (s : Small A B a) :
    c.m ≠ 0 ∨ d.m ≠ 0 ∨ d.n ≠ 0 := by
  by_contra! hn
  apply s.not_affine
  intro j hj
  by_cases hl : j ∈ B.light
  · rcases t.covers j hl with h|h|⟨_,h⟩
    · exact ⟨1,-1,by rw [h];push_cast;ring⟩
    · exact ⟨c.k,c.l,by simp [h,atReal,hn.1,t.no_top.1,t.no_top.2.1]⟩
    exact ⟨d.k,d.l,by simp [h,atReal,hn.2.1,hn.2.2,t.no_top.2.2]⟩
  exact ⟨1,0,by simp [s.eq.swap.unit hj hl]⟩

end Letac.Rolls
