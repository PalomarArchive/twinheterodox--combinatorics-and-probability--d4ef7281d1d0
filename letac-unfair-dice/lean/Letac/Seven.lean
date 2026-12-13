module

public import Letac.Six
public import Letac.Cert.N5P0
public import Letac.Cert.N5P1
public import Letac.Cert.N5P2
public import Letac.Cert.N5P3
public import Letac.Cert.N5P4
public import Letac.Cert.N5P5

@[expose] public section
namespace Letac
open Packed

theorem no_one_seven : excludes 1 7 := by
  apply single_exclusion (n := 5) (by decide)
  intro l hl
  have : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 ∨ l = 5 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl
  · exact allN5P0
  · exact allN5P1
  · exact allN5P2
  · exact allN5P3
  · exact allN5P4
  · exact allN5P5

theorem uniform.eight_partner {A B : Die} (h : uniform A B) (ha : A.light.card = 1) :
    8 ≤ B.light.card := by
  have := h.seven_partner ha
  have h₇ : B.light.card ≠ 7 := no_one_seven A B h ha
  omega

end Letac
