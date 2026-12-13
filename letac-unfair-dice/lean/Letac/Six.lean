module

public import Letac.Coverage
public import Letac.Cert.N4P0
public import Letac.Cert.N4P1
public import Letac.Cert.N4P2
public import Letac.Cert.N4P3
public import Letac.Cert.N4P4

@[expose] public section
namespace Letac
open Packed

theorem no_one_six : excludes 1 6 := by
  apply single_exclusion (n := 4) (by decide)
  intro l hl
  have : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl
  · exact allN4P0
  · exact allN4P1
  · exact allN4P2
  · exact allN4P3
  · exact allN4P4

theorem uniform.seven_partner {A B : Die} (h : uniform A B) (ha : A.light.card = 1) :
    7 ≤ B.light.card := by
  have := h.five ha
  have h₅ : B.light.card ≠ 5 := no_one_five A B h ha
  have h₆ : B.light.card ≠ 6 := no_one_six A B h ha
  omega

theorem seven_of_positions (h₂₄ : excludes 2 4) (h₃₃ : excludes 3 3)
    (h₂₅ : excludes 2 5) (h₃₄ : excludes 3 4) : seven :=
  reduction no_two_three no_one_five h₂₄ h₃₃ no_one_six h₂₅ h₃₄

end Letac
