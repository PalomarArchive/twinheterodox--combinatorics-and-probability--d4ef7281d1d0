module

public import Letac.Place24P0
public import Letac.Place24P1
public import Letac.Place24P2
public import Letac.Place24P3
public import Letac.Place24P4
public import Letac.Place24P5
public import Letac.Place24P6
public import Letac.Place24P7
public import Letac.Place24P8
public import Letac.Place24P9
public import Letac.Place24P10
public import Letac.Place24P11
public import Letac.Place24P12

@[expose] public section
noncomputable section
namespace Letac.Grid
open Finset

namespace TwoFour
variable {A B : Die} {x X y n r Y : ℤ} (s : TwoFour A B x X y n r Y)
include s

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096


theorem impossible : False := by
  have lxX := s.xX
  have lyn := s.yn
  have lnr := s.nr
  have lrY := s.rY
  have spans := s.spans
  by_cases e0 : x+n = X+y
  · by_cases e1 : x+r = X+y
    · omega
    · by_cases e2 : x+r = X+n
      · by_cases e3 : x+Y = X+n
        · omega
        · by_cases e4 : x+Y = X+r
          · exact s.case12 e0 e1 e2 e3 e4
          · exact s.case6 e0 e1 e2 e3 e4
      · by_cases e3 : x+Y = X+n
        · by_cases e4 : x+Y = X+r
          · omega
          · exact s.case7 e0 e1 e2 e3 e4
        · by_cases e4 : x+Y = X+r
          · exact s.case8 e0 e1 e2 e3 e4
          · exact s.case1 e0 e1 e2 e3 e4
  · by_cases e1 : x+r = X+y
    · by_cases e2 : x+r = X+n
      · omega
      · by_cases e3 : x+Y = X+n
        · by_cases e4 : x+Y = X+r
          · omega
          · exact s.case9 e0 e1 e2 e3 e4
        · by_cases e4 : x+Y = X+r
          · exact s.case10 e0 e1 e2 e3 e4
          · exact s.case2 e0 e1 e2 e3 e4
    · by_cases e2 : x+r = X+n
      · by_cases e3 : x+Y = X+n
        · omega
        · by_cases e4 : x+Y = X+r
          · exact s.case11 e0 e1 e2 e3 e4
          · exact s.case3 e0 e1 e2 e3 e4
      · by_cases e3 : x+Y = X+n
        · by_cases e4 : x+Y = X+r
          · omega
          · exact s.case4 e0 e1 e2 e3 e4
        · by_cases e4 : x+Y = X+r
          · exact s.case5 e0 e1 e2 e3 e4
          · exact s.case0 e0 e1 e2 e3 e4

end TwoFour
end Letac.Grid

namespace Letac

theorem no_two_four : excludes 2 4 := by
  intro A B h ha hb
  obtain ⟨_,_,_,_,_,_,s⟩ := Grid.makeTwoFour h ha hb
  exact s.impossible

end Letac
