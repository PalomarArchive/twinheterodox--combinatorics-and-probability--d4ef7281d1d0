module

public import LetacRolls.Strict
public import LetacRolls.Cases

@[expose] public section
namespace Letac.Rolls
open Finset

variable {A B : Die} {a : ℝ}

open Exceptional in
theorem special_impossible (s : Small A B a) (t : Alphabet B a specialC specialD)
    (h : Listed A B a specialC Exceptional.rows) : False := by
  apply (not_lt_of_ge (t.upper s h (w:=cost) certificate.1))
  refine (bonus_pos s t h).trans_le (sum_le_sum fun k hk ↦ ?_)
  exact of_decide_eq_true (List.all_eq_true.mp certificate.2 _ (h (in_sums hk)))

theorem four (h : uniform A B) (ha : (classes A).card ≤ 2) (hb : (classes B).card ≤ 4)
    (hr : ∀ k, (pairs A B k).card ≤ 3) : A.fair ∧ B.fair := by
  suffices hf : A.fair from ⟨hf,h.fair_iff.mp hf⟩
  by_contra hn
  obtain ⟨a,⟨s⟩⟩ := small h ha hb hn
  obtain ⟨c,d,hc,hd,t⟩ := s.alphabet hr
  obtain ⟨p,hp⟩ := s.law
  obtain ⟨rfl,rfl,rfl⟩ := t.dispatch s hp hr hc hd classified
  exact special_impossible s t (t.valid s hp hr)

theorem at_least_four (h : uniform A B) (ha : (classes A).card ≤ 2) (hb : (classes B).card ≤ 4)
    (hn : ¬A.fair ∨ ¬B.fair) : ∃ k, 4 ≤ (pairs A B k).card := by
  by_contra! he
  obtain ⟨h₁,h₂⟩ := four h ha hb (fun k ↦ Nat.le_of_lt_succ (he k))
  exact hn.elim (· h₁) (· h₂)

end Letac.Rolls
