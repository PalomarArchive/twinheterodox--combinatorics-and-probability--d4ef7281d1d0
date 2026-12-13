module

public import LetacRolls.Products

@[expose] public section
noncomputable section
namespace Letac.Rolls
open Finset Matrix

/-- The kernel of evaluation on symmetric matrices is zero. Over the rationals
this is independence of the products with indices taken up to order. -/
def independentProducts (B : Die) :=
  ∀ M : Matrix ↥(classes B) ↥(classes B) ℚ,
    Mᵀ = M → evaluate (classMask B) M = 0 → M = 0

theorem independent_fair {A B : Die} (h : uniform A B) (hd : dimension A ≤ 2)
    (hi : independentProducts B) : A.fair ∧ B.fair := by
  suffices ha : A.fair from ⟨ha,h.fair_iff.mp ha⟩
  by_contra hn
  rw [A.fair_iff] at hn
  obtain ⟨x,hx⟩ := card_pos.mp (Nat.pos_of_ne_zero hn)
  obtain ⟨_,_,M,_,hM,i,hr⟩ :=
    class_products h hd (mem_filter.mp hx).1 (light_irrational h hx)
  rw [hi _ (hM i).1 (hM i).2,rank_zero] at hr
  contradiction

end Letac.Rolls
