module

public import Letac.Strip
public import Letac.Layouts

@[expose] public section
noncomputable section
namespace Letac.Wide
open Finset

variable {A B : Die} {x m X y n r Y : ℤ}

def rowSet (A B : Die) (u j : ℤ) (S : Finset ℤ) (l : ℕ) :=
  ∃ T ⊆ S.erase j, T.card = l ∧ A.weight u * B.weight j + ∑ i ∈ T, B.weight i = 1

theorem ThreeFour.constant_rows (s : ThreeFour A B x m X y n r Y)
    (hd : distinctTotals A.light B.light)
    (hx : ∀ i ∈ B.light, rowSet A B x i B.light 2)
    (hm : rowSet A B m y B.light 2)
    (hX : rowSet A B X y B.light 2) : False := by
  have hb : B.light.card = 4 := by
    have := s.yn
    have := s.nr
    have := s.rY
    rw [s.bl,card_insert_of_notMem (by simp only [mem_insert,mem_singleton];omega),
      card_insert_of_notMem (by simp only [mem_insert,mem_singleton];omega),card_pair s.rY.ne]
  have he := Counts.equal_on_four (b := B.weight) (s.unif.fraction s.hx) hb
    (l := 2) (by decide) hx
  have eq (i : ℤ) (hi : rowSet A B i y B.light 2) :
      A.weight i * B.weight y + (2 : ℕ) * B.weight y = 1 := by
    obtain ⟨S,hS,hs,e⟩ := hi
    have e' : ∑ j ∈ S, B.weight j = ∑ _j ∈ S, B.weight y :=
      sum_congr rfl fun j hj ↦ he j (mem_erase.mp (hS hj)).2 y s.hy
    rwa [e',sum_const,nsmul_eq_mul,hs] at e
  have h0 := eq x (hx y s.hy)
  apply Counts.monochrome s.unif ⟨_,s.hx⟩ ⟨_,s.hy⟩ _ _ hd (by decide) h0
  · intro i hi
    have ha : rowSet A B i y B.light 2 := by
      rw [s.al,mem_insert,mem_insert,mem_singleton] at hi
      rcases hi with rfl|rfl|rfl
      · exact hx y s.hy
      · exact hm
      · exact hX
    exact mul_right_cancel₀ (s.unif.swap.fraction s.hy).1.ne'
      (add_right_cancel ((eq i ha).trans h0.symm))
  · exact fun i hi ↦ he i hi y s.hy

end Letac.Wide
