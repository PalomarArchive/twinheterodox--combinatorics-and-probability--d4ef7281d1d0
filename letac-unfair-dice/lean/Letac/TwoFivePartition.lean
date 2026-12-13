module

public import Letac.Basis25P1
public import Letac.Basis25P2
public import Letac.Basis25P3
public import Letac.Basis25P4
public import Letac.Basis25P5
public import Letac.Basis25P6
public import Letac.Basis25P7
public import Letac.Basis25P8
public import Letac.Basis25P9
public import Letac.Basis25P10
public import Letac.Basis25P11
public import Letac.Basis25P12
public import Letac.Basis25P13
public import Letac.Basis25P14
public import Letac.Basis25P15
public import Letac.Basis25P16
public import Letac.Basis25P17
public import Letac.Basis25P18
public import Letac.Basis25P19
public import Letac.Basis25P20
public import Letac.Basis25P21
public import Letac.Basis25P22
public import Letac.Basis25P23
public import Letac.Basis25P24
public import Letac.Basis25P25
public import Letac.Basis25P26
public import Letac.Basis25P27
public import Letac.Basis25P28
public import Letac.Basis25P29
public import Letac.Basis25P30
public import Letac.Basis25P31
public import Letac.Basis25P32
public import Letac.Basis25P33
public import Letac.Basis25P34
public import Letac.Basis25P35
public import Letac.Basis25P36
public import Letac.Basis25P37
public import Letac.Basis25P38
public import Letac.Basis25P39
public import Letac.Basis25P40

@[expose] public section
noncomputable section
namespace Letac.Wide
open Finset Grid

namespace TwoFive
variable {A B : Die} {x X y n r t Y : ℤ} (s : TwoFive A B x X y n r t Y)
include s

set_option maxHeartbeats 36000000
set_option maxRecDepth 4096


theorem cover (h0 : x+n ≠ X+y →
      x+r ≠ X+y →
      x+t ≠ X+y →
      x+r ≠ X+n →
      x+t ≠ X+n →
      x+Y ≠ X+n →
      x+t ≠ X+r →
      x+Y ≠ X+r →
      x+Y ≠ X+t → False) : False := by
  have lxX := s.xX
  have lyn := s.yn
  have lnr := s.nr
  have lrt := s.rt
  have ltY := s.tY
  have spans := s.spans
  by_cases e0 : x+n = X+y
  · by_cases e1 : x+r = X+y
    · omega
    · by_cases e2 : x+t = X+y
      · omega
      · by_cases e3 : x+r = X+n
        · by_cases e4 : x+t = X+n
          · omega
          · by_cases e5 : x+Y = X+n
            · omega
            · by_cases e6 : x+t = X+r
              · by_cases e7 : x+Y = X+r
                · omega
                · by_cases e8 : x+Y = X+t
                  · exact s.case40 e0 e1 e2 e3 e4 e5 e6 e7 e8
                  · exact s.case30 e0 e1 e2 e3 e4 e5 e6 e7 e8
              · by_cases e7 : x+Y = X+r
                · by_cases e8 : x+Y = X+t
                  · omega
                  · exact s.case31 e0 e1 e2 e3 e4 e5 e6 e7 e8
                · by_cases e8 : x+Y = X+t
                  · exact s.case32 e0 e1 e2 e3 e4 e5 e6 e7 e8
                  · exact s.case10 e0 e1 e2 e3 e4 e5 e6 e7 e8
        · by_cases e4 : x+t = X+n
          · by_cases e5 : x+Y = X+n
            · omega
            · by_cases e6 : x+t = X+r
              · omega
              · by_cases e7 : x+Y = X+r
                · by_cases e8 : x+Y = X+t
                  · omega
                  · exact s.case33 e0 e1 e2 e3 e4 e5 e6 e7 e8
                · by_cases e8 : x+Y = X+t
                  · exact s.case34 e0 e1 e2 e3 e4 e5 e6 e7 e8
                  · exact s.case11 e0 e1 e2 e3 e4 e5 e6 e7 e8
          · by_cases e5 : x+Y = X+n
            · by_cases e6 : x+t = X+r
              · omega
              · by_cases e7 : x+Y = X+r
                · omega
                · by_cases e8 : x+Y = X+t
                  · omega
                  · exact s.case13 e0 e1 e2 e3 e4 e5 e6 e7 e8
            · by_cases e6 : x+t = X+r
              · by_cases e7 : x+Y = X+r
                · omega
                · by_cases e8 : x+Y = X+t
                  · exact s.case35 e0 e1 e2 e3 e4 e5 e6 e7 e8
                  · exact s.case12 e0 e1 e2 e3 e4 e5 e6 e7 e8
              · by_cases e7 : x+Y = X+r
                · by_cases e8 : x+Y = X+t
                  · omega
                  · exact s.case14 e0 e1 e2 e3 e4 e5 e6 e7 e8
                · by_cases e8 : x+Y = X+t
                  · exact s.case15 e0 e1 e2 e3 e4 e5 e6 e7 e8
                  · exact s.case1 e0 e1 e2 e3 e4 e5 e6 e7 e8
  · by_cases e1 : x+r = X+y
    · by_cases e2 : x+t = X+y
      · omega
      · by_cases e3 : x+r = X+n
        · omega
        · by_cases e4 : x+t = X+n
          · by_cases e5 : x+Y = X+n
            · omega
            · by_cases e6 : x+t = X+r
              · omega
              · by_cases e7 : x+Y = X+r
                · by_cases e8 : x+Y = X+t
                  · omega
                  · exact s.case36 e0 e1 e2 e3 e4 e5 e6 e7 e8
                · by_cases e8 : x+Y = X+t
                  · exact s.case37 e0 e1 e2 e3 e4 e5 e6 e7 e8
                  · exact s.case16 e0 e1 e2 e3 e4 e5 e6 e7 e8
          · by_cases e5 : x+Y = X+n
            · by_cases e6 : x+t = X+r
              · omega
              · by_cases e7 : x+Y = X+r
                · omega
                · by_cases e8 : x+Y = X+t
                  · omega
                  · exact s.case18 e0 e1 e2 e3 e4 e5 e6 e7 e8
            · by_cases e6 : x+t = X+r
              · by_cases e7 : x+Y = X+r
                · omega
                · by_cases e8 : x+Y = X+t
                  · exact s.case38 e0 e1 e2 e3 e4 e5 e6 e7 e8
                  · exact s.case17 e0 e1 e2 e3 e4 e5 e6 e7 e8
              · by_cases e7 : x+Y = X+r
                · by_cases e8 : x+Y = X+t
                  · omega
                  · exact s.case19 e0 e1 e2 e3 e4 e5 e6 e7 e8
                · by_cases e8 : x+Y = X+t
                  · exact s.case20 e0 e1 e2 e3 e4 e5 e6 e7 e8
                  · exact s.case2 e0 e1 e2 e3 e4 e5 e6 e7 e8
    · by_cases e2 : x+t = X+y
      · by_cases e3 : x+r = X+n
        · omega
        · by_cases e4 : x+t = X+n
          · omega
          · by_cases e5 : x+Y = X+n
            · by_cases e6 : x+t = X+r
              · omega
              · by_cases e7 : x+Y = X+r
                · omega
                · by_cases e8 : x+Y = X+t
                  · omega
                  · exact s.case24 e0 e1 e2 e3 e4 e5 e6 e7 e8
            · by_cases e6 : x+t = X+r
              · omega
              · by_cases e7 : x+Y = X+r
                · by_cases e8 : x+Y = X+t
                  · omega
                  · exact s.case25 e0 e1 e2 e3 e4 e5 e6 e7 e8
                · by_cases e8 : x+Y = X+t
                  · exact s.case26 e0 e1 e2 e3 e4 e5 e6 e7 e8
                  · exact s.case4 e0 e1 e2 e3 e4 e5 e6 e7 e8
      · by_cases e3 : x+r = X+n
        · by_cases e4 : x+t = X+n
          · omega
          · by_cases e5 : x+Y = X+n
            · omega
            · by_cases e6 : x+t = X+r
              · by_cases e7 : x+Y = X+r
                · omega
                · by_cases e8 : x+Y = X+t
                  · exact s.case39 e0 e1 e2 e3 e4 e5 e6 e7 e8
                  · exact s.case21 e0 e1 e2 e3 e4 e5 e6 e7 e8
              · by_cases e7 : x+Y = X+r
                · by_cases e8 : x+Y = X+t
                  · omega
                  · exact s.case22 e0 e1 e2 e3 e4 e5 e6 e7 e8
                · by_cases e8 : x+Y = X+t
                  · exact s.case23 e0 e1 e2 e3 e4 e5 e6 e7 e8
                  · exact s.case3 e0 e1 e2 e3 e4 e5 e6 e7 e8
        · by_cases e4 : x+t = X+n
          · by_cases e5 : x+Y = X+n
            · omega
            · by_cases e6 : x+t = X+r
              · omega
              · by_cases e7 : x+Y = X+r
                · by_cases e8 : x+Y = X+t
                  · omega
                  · exact s.case27 e0 e1 e2 e3 e4 e5 e6 e7 e8
                · by_cases e8 : x+Y = X+t
                  · exact s.case28 e0 e1 e2 e3 e4 e5 e6 e7 e8
                  · exact s.case5 e0 e1 e2 e3 e4 e5 e6 e7 e8
          · by_cases e5 : x+Y = X+n
            · by_cases e6 : x+t = X+r
              · omega
              · by_cases e7 : x+Y = X+r
                · omega
                · by_cases e8 : x+Y = X+t
                  · omega
                  · exact s.case7 e0 e1 e2 e3 e4 e5 e6 e7 e8
            · by_cases e6 : x+t = X+r
              · by_cases e7 : x+Y = X+r
                · omega
                · by_cases e8 : x+Y = X+t
                  · exact s.case29 e0 e1 e2 e3 e4 e5 e6 e7 e8
                  · exact s.case6 e0 e1 e2 e3 e4 e5 e6 e7 e8
              · by_cases e7 : x+Y = X+r
                · by_cases e8 : x+Y = X+t
                  · omega
                  · exact s.case8 e0 e1 e2 e3 e4 e5 e6 e7 e8
                · by_cases e8 : x+Y = X+t
                  · exact s.case9 e0 e1 e2 e3 e4 e5 e6 e7 e8
                  · exact h0 e0 e1 e2 e3 e4 e5 e6 e7 e8

end TwoFive
end Letac.Wide
