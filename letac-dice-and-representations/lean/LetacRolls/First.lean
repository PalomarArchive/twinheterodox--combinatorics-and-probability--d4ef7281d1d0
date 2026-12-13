module

public import LetacRolls.Products

@[expose] public section
noncomputable section
namespace Letac.Rolls
open Finset
open scoped Classical

def tight (A B : Die) := ∀ k, (pairs A B k).card ≤ 3

structure Small (A B : Die) (a : ℝ) where
  eq : uniform A B
  few : (classes B).card ≤ 4
  ha : A.light.Nonempty
  hb : B.light.Nonempty
  value : ∀ i ∈ A.light, A.weight i = a
  indep : free a

variable {A B : Die} {a : ℝ}

theorem two_dim (A : Die) (ha : (A.labels.image A.p).card ≤ 2) : dimension A ≤ 2 := by
  unfold dimension
  rw [← Finset.coe_image]
  exact (finrank_span_le_card _).trans (by simpa using ha)

theorem small (h : uniform A B) (ha : (classes A).card ≤ 2)
    (hb : (classes B).card ≤ 4) (hn : ¬A.fair) :
    ∃ a, Nonempty (Small A B a) := by
  rw [Die.fair_iff] at hn
  have hA := card_pos.mp (Nat.pos_of_ne_zero hn)
  have hB : B.light.Nonempty := (h.partner hA).imp fun _ h ↦ h.1
  obtain ⟨i,hi⟩ := hA
  obtain ⟨v,hv⟩ := h.single_value ha
  refine ⟨A.weight i,⟨⟨h,hb,⟨i,hi⟩,hB,?_,high_degree h (two_dim A ha)
    (mem_filter.mp hi).1 (light_irrational h hi)⟩⟩⟩
  intro j hj
  rw [Die.weight,Die.weight,hv j hj,hv i hi]

namespace Small
variable (s : Small A B a)

def firstA := A.light.min' s.ha
def firstB := B.light.min' s.hb
def second := s.firstA + s.firstB - base A

theorem lightA : s.firstA ∈ A.light := min'_mem ..
theorem lightB : s.firstB ∈ B.light := min'_mem ..

theorem complementary : B.weight s.firstB = 1-a := by
  have e : A.weight s.firstA + B.weight s.firstB = 1 := s.eq.endpoint s.ha s.hb true
  rw [s.value _ s.lightA] at e
  linarith

theorem at_second : (s.firstA,s.firstB) ∈ pairs A B (base A + s.second) := by
  exact mem_pairs.mpr ⟨(mem_filter.mp s.lightA).1,(mem_filter.mp s.lightB).1,
    by unfold second;omega⟩

theorem only_first {i j k : ℤ} (hn : k ≤ s.second)
    (hp : (i,j) ∈ pairs A B (base A+k)) (hi : i ∈ A.light) (hj : j ∈ B.light) :
    (i,j)=(s.firstA,s.firstB) := by
  have hu : s.firstA ≤ i := A.light.min'_le _ hi
  have hv : s.firstB ≤ j := B.light.min'_le _ hj
  have he := (mem_pairs.mp hp).2.2
  unfold second at hn
  exact Prod.ext (by dsimp;omega) (by dsimp;omega)

end Small
end Letac.Rolls
