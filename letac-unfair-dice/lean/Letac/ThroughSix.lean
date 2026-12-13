module

public import Letac.Seven
public import Letac.TwoFourCover
public import Letac.ThreeCover

@[expose] public section
namespace Letac

theorem through_six (A B : Die) (h : uniform A B) (hs : A.light.card + B.light.card ≤ 6) :
    A.fair ∧ B.fair := by
  by_cases h₅ : A.light.card + B.light.card ≤ 5
  · exact through_five A B h h₅
  have h₁ : A.light.card ≠ 1 := fun e ↦ by have := h.seven_partner e;omega
  have h₂ : B.light.card ≠ 1 := fun e ↦ by have := h.swap.seven_partner e;omega
  have h₃ : A.light.card ≠ 2 := fun e ↦ no_two_four A B h e (by omega)
  have h₄ : B.light.card ≠ 2 := fun e ↦ no_two_four B A h.swap e (by omega)
  have h₆ : A.light.card ≠ 3 := fun e ↦ no_three_three A B h e (by omega)
  have hf : A.light.card = 0 ↔ B.light.card = 0 := by
    rw [← Die.fair_iff,← Die.fair_iff]
    exact h.fair_iff
  rw [Die.fair_iff,Die.fair_iff]
  omega

theorem seven_of_last_two (h₂₅ : excludes 2 5) (h₃₄ : excludes 3 4) : seven :=
  seven_of_positions no_two_four no_three_three h₂₅ h₃₄

end Letac
