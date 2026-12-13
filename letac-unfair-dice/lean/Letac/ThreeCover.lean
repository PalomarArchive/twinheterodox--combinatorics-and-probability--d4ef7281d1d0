module

public import Letac.Place33P0
public import Letac.Place33P1
public import Letac.Place33P2
public import Letac.Place33P3
public import Letac.Place33P4
public import Letac.Place33P5
public import Letac.Place33P6
public import Letac.Place33P7
public import Letac.Place33P8
public import Letac.Place33P9
public import Letac.Place33P10
public import Letac.Place33P11
public import Letac.Place33P12
public import Letac.Place33P13
public import Letac.Place33P14
public import Letac.Place33P15
public import Letac.Place33P16
public import Letac.Place33P17

@[expose] public section
noncomputable section
namespace Letac.Grid
open Finset

namespace Three
variable {A B : Die} {x m X y n Y : ℤ} (s : Three A B x m X y n Y)
include s

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096


theorem impossible : False := by
  have lxm := s.xm
  have lmX := s.mX
  have lyn := s.yn
  have lnY := s.nY
  have spans := s.spans
  by_cases e0 : x+n = m+y
  · by_cases e1 : x+Y = m+n
    · by_cases e2 : x+n = X+y
      · omega
      · by_cases e3 : x+Y = X+n
        · omega
        · by_cases e4 : m+n = X+y
          · omega
          · by_cases e5 : m+Y = X+n
            · omega
            · exact s.case7 e0 e1 e2 e3 e4 e5
    · by_cases e2 : x+n = X+y
      · omega
      · by_cases e3 : x+Y = X+n
        · by_cases e4 : m+n = X+y
          · by_cases e5 : m+Y = X+n
            · omega
            · exact s.case16 e0 e1 e2 e3 e4 e5
          · by_cases e5 : m+Y = X+n
            · omega
            · exact s.case8 e0 e1 e2 e3 e4 e5
        · by_cases e4 : m+n = X+y
          · by_cases e5 : m+Y = X+n
            · omega
            · exact s.case9 e0 e1 e2 e3 e4 e5
          · by_cases e5 : m+Y = X+n
            · omega
            · exact s.case1 e0 e1 e2 e3 e4 e5
  · by_cases e1 : x+Y = m+n
    · by_cases e2 : x+n = X+y
      · by_cases e3 : x+Y = X+n
        · omega
        · by_cases e4 : m+n = X+y
          · omega
          · by_cases e5 : m+Y = X+n
            · exact s.case17 e0 e1 e2 e3 e4 e5
            · exact s.case10 e0 e1 e2 e3 e4 e5
      · by_cases e3 : x+Y = X+n
        · omega
        · by_cases e4 : m+n = X+y
          · omega
          · by_cases e5 : m+Y = X+n
            · exact s.case13 e0 e1 e2 e3 e4 e5
            · exact s.case3 e0 e1 e2 e3 e4 e5
    · by_cases e2 : x+n = X+y
      · by_cases e3 : x+Y = X+n
        · by_cases e4 : m+n = X+y
          · omega
          · by_cases e5 : m+Y = X+n
            · omega
            · exact s.case11 e0 e1 e2 e3 e4 e5
        · by_cases e4 : m+n = X+y
          · omega
          · by_cases e5 : m+Y = X+n
            · exact s.case12 e0 e1 e2 e3 e4 e5
            · exact s.case2 e0 e1 e2 e3 e4 e5
      · by_cases e3 : x+Y = X+n
        · by_cases e4 : m+n = X+y
          · by_cases e5 : m+Y = X+n
            · omega
            · exact s.case14 e0 e1 e2 e3 e4 e5
          · by_cases e5 : m+Y = X+n
            · omega
            · exact s.case4 e0 e1 e2 e3 e4 e5
        · by_cases e4 : m+n = X+y
          · by_cases e5 : m+Y = X+n
            · exact s.case15 e0 e1 e2 e3 e4 e5
            · exact s.case5 e0 e1 e2 e3 e4 e5
          · by_cases e5 : m+Y = X+n
            · exact s.case6 e0 e1 e2 e3 e4 e5
            · exact s.case0 e0 e1 e2 e3 e4 e5

end Three
end Letac.Grid

namespace Letac

theorem no_three_three : excludes 3 3 := by
  intro A B h ha hb
  have hA := Finset.card_pos.mp (show 0 < A.light.card by omega)
  have hB := Finset.card_pos.mp (show 0 < B.light.card by omega)
  rcases lt_or_gt_of_ne (h.different_light_widths hA hB) with hl|hl
  · obtain ⟨_,_,_,_,_,_,s⟩ := Grid.makeThree h ha hb hA hB hl
    exact s.impossible
  · obtain ⟨_,_,_,_,_,_,s⟩ := Grid.makeThree h.swap hb ha hB hA hl
    exact s.impossible

end Letac
