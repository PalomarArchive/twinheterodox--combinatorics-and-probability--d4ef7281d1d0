module

public import Letac.RowPattern34
public import Letac.Atlas34P0

@[expose] public section
noncomputable section
namespace Letac.Wide
open Finset Grid

namespace ThreeFour
variable {A B : Die} {x m X y n r Y : ℤ} (s : ThreeFour A B x m X y n r Y)
include s

set_option maxHeartbeats 24000000
set_option maxRecDepth 4096


set_option linter.unusedVariables false in
theorem case0
    (e0 : x+n ≠ m+y)
    (e1 : x+r ≠ m+y)
    (e2 : x+Y ≠ m+y)
    (e3 : x+r ≠ m+n)
    (e4 : x+Y ≠ m+n)
    (e5 : x+Y ≠ m+r)
    (e6 : x+n ≠ X+y)
    (e7 : x+r ≠ X+y)
    (e8 : x+r ≠ X+n)
    (e9 : x+Y ≠ X+n)
    (e10 : x+Y ≠ X+r)
    (e11 : m+n ≠ X+y)
    (e12 : m+r ≠ X+y)
    (e13 : m+Y ≠ X+y)
    (e14 : m+r ≠ X+n)
    (e15 : m+Y ≠ X+n)
    (e16 : m+Y ≠ X+r)
    : False := by
  have lxm := s.xm
  have lmX := s.mX
  have lyn := s.yn
  have lnr := s.nr
  have lrY := s.rY
  have spans := s.spans
  have wl : B.weight y = 1-A.weight x := by linarith only [s.left]
  have wr : B.weight Y = 1-A.weight X := by linarith only [s.right]
  apply w34p0end s.data (flags A B x m X y n r Y) (fun i ↦ bits _ _ _ _ _ _ _ _ _ i)
  · intro vs hvs
    simp only [w34p0direct,List.mem_cons,List.not_mem_nil,or_false] at hvs
    rcases hvs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · intro h
      have h0 : B.indicator (x+r-m) = 1 := h 38 (by decide)
      have h1 : A.indicator (x+Y-n) = 1 := h 44 (by decide)
      have h2 : A.indicator (m+Y-n) = 1 := h 100 (by decide)
      exact mixed_separate s.unif s.hr (by omega) h2 h0 h1
    · intro h
      have h0 : B.indicator (x+r-m) = 1 := h 38 (by decide)
      have h1 : A.indicator (m+Y-r) = 1 := h 102 (by decide)
      exact Grid.separate s.unif s.hx s.hY (by omega) h1 h0
    · intro h
      have h0 : B.indicator (x+r-m) = 1 := h 38 (by decide)
      have h1 : A.indicator (m+y-r) = 1 := h 60 (by decide)
      exact Grid.separate s.unif s.hx s.hy (by omega) h1 h0
    · intro h
      have h0 : A.indicator (x+n-r) = 1 := h 18 (by decide)
      have h1 : B.indicator (X+r-x) = 1 := h 148 (by decide)
      exact Grid.separate s.unif s.hX s.hn (by omega) h0 h1
    · intro h
      have h0 : A.indicator (x+n-r) = 1 := h 18 (by decide)
      have h1 : B.indicator (x+r-m) = 1 := h 38 (by decide)
      have h2 : A.indicator (X+n-r) = 1 := h 130 (by decide)
      have h3 : B.indicator (X+r-m) = 1 := h 150 (by decide)
      exact units_separate s.unif (by omega) (by omega) h0 h3 h2 h1
    · intro h
      have h0 : A.indicator (x+Y-n) = 1 := h 44 (by decide)
      have h1 : B.indicator (X+n-x) = 1 := h 134 (by decide)
      exact Grid.separate s.unif s.hX s.hY (by omega) h0 h1
    · intro h
      have h0 : B.indicator (x+r-X) = 1 := h 40 (by decide)
      have h1 : A.indicator (X+n-r) = 1 := h 130 (by decide)
      exact Grid.separate s.unif s.hx s.hn (by omega) h1 h0
    · intro h
      have h0 : A.indicator (m+y-n) = 1 := h 58 (by decide)
      have h1 : B.indicator (X+n-m) = 1 := h 136 (by decide)
      exact Grid.separate s.unif s.hX s.hy (by omega) h0 h1
    · intro h
      have h0 : A.indicator (m+Y-n) = 1 := h 100 (by decide)
      have h1 : B.indicator (X+n-m) = 1 := h 136 (by decide)
      exact Grid.separate s.unif s.hX s.hY (by omega) h0 h1
    · intro h
      have h0 : B.indicator (x+r-m) = 1 := h 38 (by decide)
      have h1 : B.indicator (x+r-X) = 1 := h 40 (by decide)
      have h2 : A.indicator (m+y-n) = 1 := h 58 (by decide)
      have h3 : A.indicator (X+y-n) = 1 := h 114 (by decide)
      exact units_separate s.unif (by omega) (by omega) h2 h0 h3 h1
    · intro h
      have h0 : A.indicator (x+n-Y) = 1 := h 20 (by decide)
      have h1 : B.indicator (m+Y-x) = 1 := h 106 (by decide)
      exact Grid.separate s.unif s.hm s.hn (by omega) h0 h1
    · intro h
      have h0 : B.indicator (x+n-m) = 1 := h 24 (by decide)
      have h1 : A.indicator (m+y-n) = 1 := h 58 (by decide)
      exact Grid.separate s.unif s.hx s.hy (by omega) h1 h0
    · intro h
      have h0 : A.indicator (x+r-n) = 1 := h 30 (by decide)
      have h1 : B.indicator (X+n-x) = 1 := h 134 (by decide)
      exact Grid.separate s.unif s.hX s.hr (by omega) h0 h1
    · intro h
      have h0 : B.indicator (x+n-m) = 1 := h 24 (by decide)
      have h1 : A.indicator (x+r-n) = 1 := h 30 (by decide)
      have h2 : B.indicator (X+n-m) = 1 := h 136 (by decide)
      have h3 : A.indicator (X+r-n) = 1 := h 142 (by decide)
      exact units_separate s.unif (by omega) (by omega) h1 h2 h3 h0
    · intro h
      have h0 : A.indicator (m+y-r) = 1 := h 60 (by decide)
      have h1 : B.indicator (X+r-m) = 1 := h 150 (by decide)
      exact Grid.separate s.unif s.hX s.hy (by omega) h0 h1
    · intro h
      have h0 : B.indicator (x+n-m) = 1 := h 24 (by decide)
      have h1 : A.indicator (m+Y-n) = 1 := h 100 (by decide)
      exact Grid.separate s.unif s.hx s.hY (by omega) h1 h0
    · intro h
      have h0 : A.indicator (m+Y-r) = 1 := h 102 (by decide)
      have h1 : B.indicator (X+r-m) = 1 := h 150 (by decide)
      exact Grid.separate s.unif s.hX s.hY (by omega) h0 h1
    · intro h
      have h0 : A.indicator (x+y-n) = 1 := h 2 (by decide)
      have h1 : B.indicator (x+n-m) = 1 := h 24 (by decide)
      have h2 : A.indicator (X+y-n) = 1 := h 114 (by decide)
      have h3 : B.indicator (X+n-m) = 1 := h 136 (by decide)
      exact units_separate s.unif (by omega) (by omega) h0 h3 h2 h1
    · intro h
      have h0 : A.indicator (x+y-r) = 1 := h 4 (by decide)
      have h1 : B.indicator (x+n-m) = 1 := h 24 (by decide)
      have h2 : A.indicator (X+y-n) = 1 := h 114 (by decide)
      have h3 : B.indicator (X+r-m) = 1 := h 150 (by decide)
      exact units_separate s.unif (by omega) (by omega) h0 h3 h2 h1
    · intro h
      have h0 : B.indicator (x+y-m) = 1 := h 10 (by decide)
      have h1 : A.indicator (m+Y-y) = 1 := h 98 (by decide)
      exact Grid.separate s.unif s.hx s.hY (by omega) h1 h0
    · intro h
      have h0 : A.indicator (x+y-n) = 1 := h 2 (by decide)
      have h1 : B.indicator (x+r-X) = 1 := h 40 (by decide)
      have h2 : A.indicator (X+y-n) = 1 := h 114 (by decide)
      exact mixed_separate s.unif s.hr (by omega) h2 h1 h0
    · intro h
      have h0 : A.indicator (x+y-r) = 1 := h 4 (by decide)
      have h1 : B.indicator (X+r-x) = 1 := h 148 (by decide)
      exact Grid.separate s.unif s.hX s.hy (by omega) h0 h1
    · intro h
      have h0 : A.indicator (x+n-r) = 1 := h 18 (by decide)
      have h1 : B.indicator (x+n-m) = 1 := h 24 (by decide)
      have h2 : A.indicator (m+y-r) = 1 := h 60 (by decide)
      exact mixed_separate s.unif s.hy (by omega) h2 h1 h0
    · intro h
      have h0 : A.indicator (x+n-r) = 1 := h 18 (by decide)
      have h1 : B.indicator (x+n-m) = 1 := h 24 (by decide)
      have h2 : B.indicator (x+r-m) = 1 := h 38 (by decide)
      exact mixed_separate s.unif.swap s.hx (by omega) h2 h0 h1
    · intro h
      have h0 : A.indicator (x+n-Y) = 1 := h 20 (by decide)
      have h1 : B.indicator (x+n-m) = 1 := h 24 (by decide)
      have h2 : A.indicator (m+y-Y) = 1 := h 62 (by decide)
      exact mixed_separate s.unif s.hy (by omega) h2 h1 h0
    · intro h
      have h0 : B.indicator (x+n-m) = 1 := h 24 (by decide)
      have h1 : A.indicator (x+r-n) = 1 := h 30 (by decide)
      have h2 : B.indicator (x+r-m) = 1 := h 38 (by decide)
      exact mixed_separate s.unif.swap s.hx (by omega) h0 h1 h2
    · intro h
      have h0 : A.indicator (x+n-Y) = 1 := h 20 (by decide)
      have h1 : B.indicator (x+n-m) = 1 := h 24 (by decide)
      have h2 : A.indicator (x+r-Y) = 1 := h 34 (by decide)
      have h3 : B.indicator (x+r-m) = 1 := h 38 (by decide)
      exact units_separate s.unif (by omega) (by omega) h0 h3 h2 h1
    · intro h
      have h0 : B.indicator (x+y-X) = 1 := h 12 (by decide)
      have h1 : A.indicator (X+n-y) = 1 := h 126 (by decide)
      exact Grid.separate s.unif s.hx s.hn (by omega) h1 h0
    · intro h
      have h0 : B.indicator (x+n-X) = 1 := h 26 (by decide)
      have h1 : A.indicator (X+y-n) = 1 := h 114 (by decide)
      exact Grid.separate s.unif s.hx s.hy (by omega) h1 h0
    · intro h
      have h0 : B.indicator (m+y-X) = 1 := h 68 (by decide)
      have h1 : A.indicator (X+n-y) = 1 := h 126 (by decide)
      exact Grid.separate s.unif s.hm s.hn (by omega) h1 h0
    · intro h
      have h0 : A.indicator (x+r-Y) = 1 := h 34 (by decide)
      have h1 : B.indicator (m+Y-x) = 1 := h 106 (by decide)
      exact Grid.separate s.unif s.hm s.hr (by omega) h0 h1
    · intro h
      have h0 : B.indicator (x+r-X) = 1 := h 40 (by decide)
      have h1 : A.indicator (X+y-r) = 1 := h 116 (by decide)
      exact Grid.separate s.unif s.hx s.hy (by omega) h1 h0
    · intro h
      have h0 : A.indicator (x+y-n) = 1 := h 2 (by decide)
      have h1 : B.indicator (x+r-m) = 1 := h 38 (by decide)
      have h2 : A.indicator (X+y-r) = 1 := h 116 (by decide)
      have h3 : B.indicator (X+n-m) = 1 := h 136 (by decide)
      exact units_separate s.unif (by omega) (by omega) h0 h3 h2 h1
    · intro h
      have h0 : A.indicator (x+y-r) = 1 := h 4 (by decide)
      have h1 : B.indicator (x+n-m) = 1 := h 24 (by decide)
      have h2 : A.indicator (X+y-r) = 1 := h 116 (by decide)
      have h3 : B.indicator (X+n-m) = 1 := h 136 (by decide)
      exact units_separate s.unif (by omega) (by omega) h0 h3 h2 h1
    · intro h
      have h0 : B.indicator (x+n-m) = 1 := h 24 (by decide)
      have h1 : B.indicator (x+n-X) = 1 := h 26 (by decide)
      have h2 : A.indicator (m+y-r) = 1 := h 60 (by decide)
      have h3 : A.indicator (X+y-r) = 1 := h 116 (by decide)
      exact units_separate s.unif (by omega) (by omega) h2 h0 h3 h1
    · intro h
      have h0 : B.indicator (x+n-m) = 1 := h 24 (by decide)
      have h1 : B.indicator (x+r-m) = 1 := h 38 (by decide)
      have h2 : A.indicator (X+y-n) = 1 := h 114 (by decide)
      have h3 : A.indicator (X+y-r) = 1 := h 116 (by decide)
      exact units_separate s.unif (by omega) (by omega) h2 h0 h3 h1
    · intro h
      have h0 : A.indicator (m+Y-y) = 1 := h 98 (by decide)
      have h1 : B.indicator (X+y-m) = 1 := h 122 (by decide)
      exact Grid.separate s.unif s.hX s.hY (by omega) h0 h1
    · intro h
      have h0 : A.indicator (x+r-n) = 1 := h 30 (by decide)
      have h1 : B.indicator (x+r-X) = 1 := h 40 (by decide)
      have h2 : A.indicator (m+y-n) = 1 := h 58 (by decide)
      have h3 : B.indicator (m+y-X) = 1 := h 68 (by decide)
      exact units_separate s.unif (by omega) (by omega) h0 h3 h2 h1
    · intro h
      have h0 : B.indicator (x+n-X) = 1 := h 26 (by decide)
      have h1 : A.indicator (m+y-n) = 1 := h 58 (by decide)
      have h2 : B.indicator (m+y-X) = 1 := h 68 (by decide)
      exact mixed_separate s.unif.swap s.hx (by omega) h0 h1 h2
    · intro h
      have h0 : A.indicator (x+n-r) = 1 := h 18 (by decide)
      have h1 : B.indicator (x+n-X) = 1 := h 26 (by decide)
      have h2 : A.indicator (m+y-r) = 1 := h 60 (by decide)
      have h3 : B.indicator (m+y-X) = 1 := h 68 (by decide)
      exact units_separate s.unif (by omega) (by omega) h0 h3 h2 h1
    · intro h
      have h0 : A.indicator (x+n-r) = 1 := h 18 (by decide)
      have h1 : B.indicator (x+n-X) = 1 := h 26 (by decide)
      have h2 : B.indicator (x+r-X) = 1 := h 40 (by decide)
      exact mixed_separate s.unif.swap s.hx (by omega) h2 h0 h1
    · intro h
      have h0 : A.indicator (m+y-n) = 1 := h 58 (by decide)
      have h1 : B.indicator (m+y-X) = 1 := h 68 (by decide)
      have h2 : A.indicator (X+y-n) = 1 := h 114 (by decide)
      exact mixed_separate s.unif s.hy (by omega) h2 h1 h0
    · intro h
      have h0 : A.indicator (x+r-n) = 1 := h 30 (by decide)
      have h1 : B.indicator (x+r-X) = 1 := h 40 (by decide)
      have h2 : A.indicator (X+y-n) = 1 := h 114 (by decide)
      exact mixed_separate s.unif s.hy (by omega) h2 h1 h0
    · intro h
      have h0 : A.indicator (x+r-n) = 1 := h 30 (by decide)
      have h1 : B.indicator (x+r-m) = 1 := h 38 (by decide)
      have h2 : A.indicator (X+y-n) = 1 := h 114 (by decide)
      have h3 : B.indicator (X+y-m) = 1 := h 122 (by decide)
      exact units_separate s.unif (by omega) (by omega) h0 h3 h2 h1
    · intro h
      have h0 : B.indicator (x+n-m) = 1 := h 24 (by decide)
      have h1 : A.indicator (X+y-n) = 1 := h 114 (by decide)
      have h2 : B.indicator (X+y-m) = 1 := h 122 (by decide)
      exact mixed_separate s.unif.swap s.hx (by omega) h0 h1 h2
    · intro h
      have h0 : A.indicator (m+y-r) = 1 := h 60 (by decide)
      have h1 : B.indicator (m+y-X) = 1 := h 68 (by decide)
      have h2 : A.indicator (X+y-r) = 1 := h 116 (by decide)
      exact mixed_separate s.unif s.hy (by omega) h2 h1 h0
    · intro h
      have h0 : B.indicator (x+r-m) = 1 := h 38 (by decide)
      have h1 : A.indicator (X+y-r) = 1 := h 116 (by decide)
      have h2 : B.indicator (X+y-m) = 1 := h 122 (by decide)
      exact mixed_separate s.unif.swap s.hx (by omega) h0 h1 h2
    · intro h
      have h0 : A.indicator (m+y-r) = 1 := h 60 (by decide)
      have h1 : A.indicator (X+y-r) = 1 := h 116 (by decide)
      have h2 : B.indicator (X+y-m) = 1 := h 122 (by decide)
      exact mixed_separate s.unif s.hy (by omega) h0 h2 h1
    · intro h
      have h0 : A.indicator (x+n-r) = 1 := h 18 (by decide)
      have h1 : B.indicator (x+n-m) = 1 := h 24 (by decide)
      have h2 : A.indicator (X+y-r) = 1 := h 116 (by decide)
      have h3 : B.indicator (X+y-m) = 1 := h 122 (by decide)
      exact units_separate s.unif (by omega) (by omega) h0 h3 h2 h1
    · intro h
      have h0 : A.indicator (m+Y-r) = 1 := h 102 (by decide)
      have h1 : A.indicator (X+y-r) = 1 := h 116 (by decide)
      have h2 : B.indicator (X+y-m) = 1 := h 122 (by decide)
      exact mixed_separate s.unif s.hY (by omega) h0 h2 h1
    · intro h
      have h0 : A.indicator (x+n-r) = 1 := h 18 (by decide)
      have h1 : B.indicator (x+n-X) = 1 := h 26 (by decide)
      have h2 : A.indicator (X+y-r) = 1 := h 116 (by decide)
      exact mixed_separate s.unif s.hy (by omega) h2 h1 h0
    · intro h
      have h0 : A.indicator (x+Y-r) = 1 := h 46 (by decide)
      have h1 : B.indicator (X+r-x) = 1 := h 148 (by decide)
      exact Grid.separate s.unif s.hX s.hY (by omega) h0 h1
    · intro h
      have h0 : B.indicator (x+n-m) = 1 := h 24 (by decide)
      have h1 : A.indicator (x+Y-r) = 1 := h 46 (by decide)
      have h2 : A.indicator (m+Y-r) = 1 := h 102 (by decide)
      exact mixed_separate s.unif s.hn (by omega) h2 h0 h1
    · intro h
      have h0 : A.indicator (x+r-n) = 1 := h 30 (by decide)
      have h1 : B.indicator (x+r-m) = 1 := h 38 (by decide)
      have h2 : A.indicator (m+y-n) = 1 := h 58 (by decide)
      exact mixed_separate s.unif s.hy (by omega) h2 h1 h0
    · intro h
      have h0 : A.indicator (x+r-Y) = 1 := h 34 (by decide)
      have h1 : B.indicator (x+r-m) = 1 := h 38 (by decide)
      have h2 : A.indicator (m+y-Y) = 1 := h 62 (by decide)
      exact mixed_separate s.unif s.hy (by omega) h2 h1 h0
    · intro h
      have h0 : A.indicator (m+y-r) = 1 := h 60 (by decide)
      have h1 : A.indicator (X+y-r) = 1 := h 116 (by decide)
      have h2 : B.indicator (X+n-m) = 1 := h 136 (by decide)
      exact mixed_separate s.unif s.hn (by omega) h0 h2 h1
    · intro h
      have h0 : B.indicator (x+n-X) = 1 := h 26 (by decide)
      have h1 : A.indicator (X+r-n) = 1 := h 142 (by decide)
      exact Grid.separate s.unif s.hx s.hr (by omega) h1 h0
    · intro h
      have h0 : A.indicator (x+y-n) = 1 := h 2 (by decide)
      have h1 : B.indicator (X+n-x) = 1 := h 134 (by decide)
      exact Grid.separate s.unif s.hX s.hy (by omega) h0 h1
    · intro h
      have h0 : A.indicator (x+y-r) = 1 := h 4 (by decide)
      have h1 : B.indicator (x+n-X) = 1 := h 26 (by decide)
      have h2 : A.indicator (X+y-r) = 1 := h 116 (by decide)
      exact mixed_separate s.unif s.hn (by omega) h2 h1 h0
    · intro h
      have h0 : B.indicator (x+y-X) = 1 := h 12 (by decide)
      have h1 : A.indicator (X+r-y) = 1 := h 140 (by decide)
      exact Grid.separate s.unif s.hx s.hr (by omega) h1 h0
    · intro h
      have h0 : B.indicator (x+r-X) = 1 := h 40 (by decide)
      have h1 : A.indicator (m+y-r) = 1 := h 60 (by decide)
      have h2 : B.indicator (m+y-X) = 1 := h 68 (by decide)
      exact mixed_separate s.unif.swap s.hx (by omega) h0 h1 h2
    · intro h
      have h0 : A.indicator (m+y-n) = 1 := h 58 (by decide)
      have h1 : A.indicator (X+y-n) = 1 := h 114 (by decide)
      have h2 : B.indicator (X+y-m) = 1 := h 122 (by decide)
      exact mixed_separate s.unif s.hy (by omega) h0 h2 h1
    · intro h
      have h0 : A.indicator (m+Y-n) = 1 := h 100 (by decide)
      have h1 : A.indicator (X+y-n) = 1 := h 114 (by decide)
      have h2 : B.indicator (X+y-m) = 1 := h 122 (by decide)
      exact mixed_separate s.unif s.hY (by omega) h0 h2 h1
    · intro h
      have h0 : B.indicator (x+n-m) = 1 := h 24 (by decide)
      have h1 : B.indicator (x+r-m) = 1 := h 38 (by decide)
      have h2 : A.indicator (x+Y-n) = 1 := h 44 (by decide)
      have h3 : A.indicator (x+Y-r) = 1 := h 46 (by decide)
      exact units_separate s.unif (by omega) (by omega) h2 h0 h3 h1
    · intro h
      have h0 : A.indicator (x+n-r) = 1 := h 18 (by decide)
      have h1 : B.indicator (x+n-m) = 1 := h 24 (by decide)
      have h2 : A.indicator (m+Y-r) = 1 := h 102 (by decide)
      exact mixed_separate s.unif s.hY (by omega) h2 h1 h0
    · intro h
      have h0 : A.indicator (x+r-n) = 1 := h 30 (by decide)
      have h1 : B.indicator (x+r-m) = 1 := h 38 (by decide)
      have h2 : A.indicator (m+Y-n) = 1 := h 100 (by decide)
      exact mixed_separate s.unif s.hY (by omega) h2 h1 h0
    · intro h
      have h0 : A.indicator (x+n-Y) = 1 := h 20 (by decide)
      have h1 : B.indicator (X+Y-x) = 1 := h 162 (by decide)
      exact Grid.separate s.unif s.hX s.hn (by omega) h0 h1
    · intro h
      have h0 : A.indicator (m+r-Y) = 1 := h 90 (by decide)
      have h1 : B.indicator (X+Y-m) = 1 := h 164 (by decide)
      exact Grid.separate s.unif s.hX s.hr (by omega) h0 h1
    · intro h
      have h0 : A.indicator (x+y-r) = 1 := h 4 (by decide)
      have h1 : B.indicator (m+r-x) = 1 := h 92 (by decide)
      exact Grid.separate s.unif s.hm s.hy (by omega) h0 h1
    · intro h
      have h0 : B.indicator (m+r-X) = 1 := h 96 (by decide)
      have h1 : A.indicator (X+y-r) = 1 := h 116 (by decide)
      exact Grid.separate s.unif s.hm s.hy (by omega) h1 h0
    · intro h
      have h0 : A.indicator (m+n-Y) = 1 := h 76 (by decide)
      have h1 : B.indicator (X+Y-m) = 1 := h 164 (by decide)
      exact Grid.separate s.unif s.hX s.hn (by omega) h0 h1
    · intro h
      have h0 : A.indicator (x+y-n) = 1 := h 2 (by decide)
      have h1 : B.indicator (m+n-x) = 1 := h 78 (by decide)
      exact Grid.separate s.unif s.hm s.hy (by omega) h0 h1
    · intro h
      have h0 : B.indicator (m+n-X) = 1 := h 82 (by decide)
      have h1 : A.indicator (X+y-n) = 1 := h 114 (by decide)
      exact Grid.separate s.unif s.hm s.hy (by omega) h1 h0
    · intro h
      have h0 : A.indicator (x+y-Y) = 1 := h 6 (by decide)
      have h1 : B.indicator (X+Y-x) = 1 := h 162 (by decide)
      exact Grid.separate s.unif s.hX s.hy (by omega) h0 h1
    · intro h
      have h0 : A.indicator (x+n-r) = 1 := h 18 (by decide)
      have h1 : B.indicator (m+r-x) = 1 := h 92 (by decide)
      exact Grid.separate s.unif s.hm s.hn (by omega) h0 h1
    · intro h
      have h0 : A.indicator (x+r-n) = 1 := h 30 (by decide)
      have h1 : B.indicator (m+n-x) = 1 := h 78 (by decide)
      exact Grid.separate s.unif s.hm s.hr (by omega) h0 h1
    · intro h
      have h0 : A.indicator (m+y-Y) = 1 := h 62 (by decide)
      have h1 : B.indicator (X+Y-m) = 1 := h 164 (by decide)
      exact Grid.separate s.unif s.hX s.hy (by omega) h0 h1
    · intro h
      have h0 : A.indicator (m+y-n) = 1 := h 58 (by decide)
      have h1 : A.indicator (X+y-n) = 1 := h 114 (by decide)
      have h2 : B.indicator (X+r-m) = 1 := h 150 (by decide)
      exact mixed_separate s.unif s.hr (by omega) h0 h2 h1
    · intro h
      have h0 : B.indicator (x+n-X) = 1 := h 26 (by decide)
      have h1 : B.indicator (x+r-X) = 1 := h 40 (by decide)
      have h2 : A.indicator (x+Y-n) = 1 := h 44 (by decide)
      have h3 : A.indicator (x+Y-r) = 1 := h 46 (by decide)
      exact units_separate s.unif (by omega) (by omega) h2 h0 h3 h1
    · intro h
      have h0 : B.indicator (x+Y-m) = 1 := h 52 (by decide)
      have h1 : A.indicator (m+y-Y) = 1 := h 62 (by decide)
      exact Grid.separate s.unif s.hx s.hy (by omega) h1 h0
    · intro h
      have h0 : B.indicator (m+y-X) = 1 := h 68 (by decide)
      have h1 : A.indicator (X+r-y) = 1 := h 140 (by decide)
      exact Grid.separate s.unif s.hm s.hr (by omega) h1 h0
    · intro h
      have h0 : A.indicator (x+n-r) = 1 := h 18 (by decide)
      have h1 : A.indicator (x+n-Y) = 1 := h 20 (by decide)
      have h2 : B.indicator (x+r-m) = 1 := h 38 (by decide)
      have h3 : B.indicator (x+Y-m) = 1 := h 52 (by decide)
      exact units_separate s.unif (by omega) (by omega) h0 h2 h1 h3
    · intro h
      have h0 : B.indicator (x+n-m) = 1 := h 24 (by decide)
      have h1 : A.indicator (x+r-n) = 1 := h 30 (by decide)
      have h2 : A.indicator (x+r-Y) = 1 := h 34 (by decide)
      have h3 : B.indicator (x+Y-m) = 1 := h 52 (by decide)
      exact units_separate s.unif (by omega) (by omega) h1 h0 h2 h3
    · intro h
      have h0 : B.indicator (x+y-m) = 1 := h 10 (by decide)
      have h1 : A.indicator (x+n-r) = 1 := h 18 (by decide)
      have h2 : B.indicator (X+y-m) = 1 := h 122 (by decide)
      have h3 : A.indicator (X+n-r) = 1 := h 130 (by decide)
      exact units_separate s.unif (by omega) (by omega) h1 h2 h3 h0
    · intro h
      have h0 : B.indicator (x+y-m) = 1 := h 10 (by decide)
      have h1 : B.indicator (x+Y-m) = 1 := h 52 (by decide)
      have h2 : A.indicator (m+y-r) = 1 := h 60 (by decide)
      have h3 : A.indicator (m+Y-r) = 1 := h 102 (by decide)
      exact units_separate s.unif (by omega) (by omega) h2 h1 h3 h0
    · intro h
      have h0 : B.indicator (x+y-m) = 1 := h 10 (by decide)
      have h1 : B.indicator (x+Y-m) = 1 := h 52 (by decide)
      have h2 : A.indicator (m+y-n) = 1 := h 58 (by decide)
      have h3 : A.indicator (m+Y-n) = 1 := h 100 (by decide)
      exact units_separate s.unif (by omega) (by omega) h2 h1 h3 h0
    · intro h
      have h0 : B.indicator (x+y-m) = 1 := h 10 (by decide)
      have h1 : A.indicator (m+n-y) = 1 := h 70 (by decide)
      exact Grid.separate s.unif s.hx s.hn (by omega) h1 h0
    · intro h
      have h0 : B.indicator (x+Y-m) = 1 := h 52 (by decide)
      have h1 : A.indicator (m+n-Y) = 1 := h 76 (by decide)
      exact Grid.separate s.unif s.hx s.hn (by omega) h1 h0
    · intro h
      have h0 : B.indicator (x+n-X) = 1 := h 26 (by decide)
      have h1 : B.indicator (x+r-X) = 1 := h 40 (by decide)
      have h2 : A.indicator (m+y-n) = 1 := h 58 (by decide)
      have h3 : A.indicator (m+y-r) = 1 := h 60 (by decide)
      exact units_separate s.unif (by omega) (by omega) h2 h0 h3 h1
    · intro h
      have h0 : B.indicator (x+n-m) = 1 := h 24 (by decide)
      have h1 : A.indicator (x+Y-n) = 1 := h 44 (by decide)
      have h2 : B.indicator (x+Y-m) = 1 := h 52 (by decide)
      exact mixed_separate s.unif.swap s.hx (by omega) h0 h1 h2
    · intro h
      have h0 : A.indicator (x+n-Y) = 1 := h 20 (by decide)
      have h1 : B.indicator (x+n-m) = 1 := h 24 (by decide)
      have h2 : B.indicator (x+Y-m) = 1 := h 52 (by decide)
      exact mixed_separate s.unif.swap s.hx (by omega) h2 h0 h1
    · intro h
      have h0 : A.indicator (x+Y-n) = 1 := h 44 (by decide)
      have h1 : B.indicator (x+Y-m) = 1 := h 52 (by decide)
      have h2 : A.indicator (m+Y-n) = 1 := h 100 (by decide)
      exact mixed_separate s.unif s.hY (by omega) h2 h1 h0
    · intro h
      have h0 : A.indicator (x+Y-n) = 1 := h 44 (by decide)
      have h1 : B.indicator (x+Y-m) = 1 := h 52 (by decide)
      have h2 : A.indicator (m+y-n) = 1 := h 58 (by decide)
      exact mixed_separate s.unif s.hy (by omega) h2 h1 h0
    · intro h
      have h0 : A.indicator (x+r-Y) = 1 := h 34 (by decide)
      have h1 : B.indicator (x+r-m) = 1 := h 38 (by decide)
      have h2 : B.indicator (x+Y-m) = 1 := h 52 (by decide)
      exact mixed_separate s.unif.swap s.hx (by omega) h2 h0 h1
    · intro h
      have h0 : A.indicator (x+r-n) = 1 := h 30 (by decide)
      have h1 : B.indicator (x+r-m) = 1 := h 38 (by decide)
      have h2 : A.indicator (x+Y-n) = 1 := h 44 (by decide)
      have h3 : B.indicator (x+Y-m) = 1 := h 52 (by decide)
      exact units_separate s.unif (by omega) (by omega) h0 h3 h2 h1
    · intro h
      have h0 : A.indicator (x+Y-n) = 1 := h 44 (by decide)
      have h1 : B.indicator (x+Y-m) = 1 := h 52 (by decide)
      have h2 : A.indicator (X+y-n) = 1 := h 114 (by decide)
      have h3 : B.indicator (X+y-m) = 1 := h 122 (by decide)
      exact units_separate s.unif (by omega) (by omega) h0 h3 h2 h1
    · intro h
      have h0 : B.indicator (x+r-m) = 1 := h 38 (by decide)
      have h1 : A.indicator (x+Y-r) = 1 := h 46 (by decide)
      have h2 : B.indicator (x+Y-m) = 1 := h 52 (by decide)
      exact mixed_separate s.unif.swap s.hx (by omega) h0 h1 h2
    · intro h
      have h0 : A.indicator (x+Y-r) = 1 := h 46 (by decide)
      have h1 : B.indicator (x+Y-m) = 1 := h 52 (by decide)
      have h2 : A.indicator (m+Y-r) = 1 := h 102 (by decide)
      exact mixed_separate s.unif s.hY (by omega) h2 h1 h0
    · intro h
      have h0 : A.indicator (x+Y-r) = 1 := h 46 (by decide)
      have h1 : B.indicator (x+Y-m) = 1 := h 52 (by decide)
      have h2 : A.indicator (m+y-r) = 1 := h 60 (by decide)
      exact mixed_separate s.unif s.hy (by omega) h2 h1 h0
    · intro h
      have h0 : A.indicator (x+n-r) = 1 := h 18 (by decide)
      have h1 : B.indicator (x+n-m) = 1 := h 24 (by decide)
      have h2 : A.indicator (x+Y-r) = 1 := h 46 (by decide)
      have h3 : B.indicator (x+Y-m) = 1 := h 52 (by decide)
      exact units_separate s.unif (by omega) (by omega) h0 h3 h2 h1
    · intro h
      have h0 : A.indicator (x+Y-r) = 1 := h 46 (by decide)
      have h1 : B.indicator (x+Y-m) = 1 := h 52 (by decide)
      have h2 : A.indicator (X+y-r) = 1 := h 116 (by decide)
      have h3 : B.indicator (X+y-m) = 1 := h 122 (by decide)
      exact units_separate s.unif (by omega) (by omega) h0 h3 h2 h1
  · exact pattern0 s e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16
  · simp
  · change B.indicator (X+Y-m) * A.weight m + (B.indicator (X+Y-x) * A.weight x + (A.indicator (X+Y-r) * B.weight r + (A.indicator (X+Y-n) * B.weight n + (A.indicator (X+Y-y) * (1-A.weight x) + (A.weight X * (1-A.weight X) + (-1)))))) = 0
    have h := s.equation s.hX s.hY
    rw [s.unif.swap.coeff (X+Y-x) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at h
    rw [s.unif.swap.coeff (X+Y-m) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at h
    rw [show B.coeff (X+Y-X) = B.weight Y from by rw [show X+Y-X = Y by omega,Die.coeff_light s.hY]] at h
    have hA3 : A.indicator (X+Y-Y) = 0 := by
      refine Eq.trans (congrArg A.indicator ?_) (Die.indicator_light s.hX)
      omega
    rw [hA3] at h
    rw [wl,wr] at h
    linarith only [h]
  · change B.indicator (m+r-X) * A.weight X + (B.indicator (m+r-x) * A.weight x + (A.indicator (m+r-Y) * (1-A.weight X) + (A.indicator (m+r-n) * B.weight n + (A.indicator (m+r-y) * (1-A.weight x) + (A.weight m * B.weight r + (-1)))))) = 0
    have h := s.equation s.hm s.hr
    rw [s.unif.swap.coeff (m+r-x) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at h
    rw [show B.coeff (m+r-m) = B.weight r from by rw [show m+r-m = r by omega,Die.coeff_light s.hr]] at h
    rw [s.unif.swap.coeff (m+r-X) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at h
    have hA2 : A.indicator (m+r-r) = 0 := by
      refine Eq.trans (congrArg A.indicator ?_) (Die.indicator_light s.hm)
      omega
    rw [hA2] at h
    rw [wl,wr] at h
    linarith only [h]
  · change B.indicator (m+n-X) * A.weight X + (B.indicator (m+n-x) * A.weight x + (A.indicator (m+n-Y) * (1-A.weight X) + (A.indicator (m+n-r) * B.weight r + (A.indicator (m+n-y) * (1-A.weight x) + (A.weight m * B.weight n + (-1)))))) = 0
    have h := s.equation s.hm s.hn
    rw [s.unif.swap.coeff (m+n-x) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at h
    rw [show B.coeff (m+n-m) = B.weight n from by rw [show m+n-m = n by omega,Die.coeff_light s.hn]] at h
    rw [s.unif.swap.coeff (m+n-X) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at h
    have hA1 : A.indicator (m+n-n) = 0 := by
      refine Eq.trans (congrArg A.indicator ?_) (Die.indicator_light s.hm)
      omega
    rw [hA1] at h
    rw [wl,wr] at h
    linarith only [h]
  · change B.indicator (x+y-X) * A.weight X + (B.indicator (x+y-m) * A.weight m + (A.indicator (x+y-Y) * (1-A.weight X) + (A.indicator (x+y-r) * B.weight r + (A.indicator (x+y-n) * B.weight n + (A.weight x * (1-A.weight x) + (-1)))))) = 0
    have h := s.equation s.hx s.hy
    rw [show B.coeff (x+y-x) = B.weight y from by rw [show x+y-x = y by omega,Die.coeff_light s.hy]] at h
    rw [s.unif.swap.coeff (x+y-m) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at h
    rw [s.unif.swap.coeff (x+y-X) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at h
    have hA0 : A.indicator (x+y-y) = 0 := by
      refine Eq.trans (congrArg A.indicator ?_) (Die.indicator_light s.hx)
      omega
    rw [hA0] at h
    rw [wl,wr] at h
    linarith only [h]
  · change B.indicator (X+r-m) * A.weight m + (B.indicator (X+r-x) * A.weight x + (A.indicator (X+r-n) * B.weight n + (A.indicator (X+r-y) * (1-A.weight x) + (A.weight X * B.weight r + (-1))))) = 0
    have h := s.equation s.hX s.hr
    rw [s.unif.swap.coeff (X+r-x) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at h
    rw [s.unif.swap.coeff (X+r-m) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at h
    rw [show B.coeff (X+r-X) = B.weight r from by rw [show X+r-X = r by omega,Die.coeff_light s.hr]] at h
    have hA2 : A.indicator (X+r-r) = 0 := by
      refine Eq.trans (congrArg A.indicator ?_) (Die.indicator_light s.hX)
      omega
    rw [hA2] at h
    have hA3 : A.indicator (X+r-Y) = 0 := by
      refine Eq.trans (congrArg A.indicator ?_) (s.a1 _ s.hr)
      omega
    rw [hA3] at h
    rw [wl,wr] at h
    linarith only [h]
  · change B.indicator (X+n-m) * A.weight m + (B.indicator (X+n-x) * A.weight x + (A.indicator (X+n-r) * B.weight r + (A.indicator (X+n-y) * (1-A.weight x) + (A.weight X * B.weight n + (-1))))) = 0
    have h := s.equation s.hX s.hn
    rw [s.unif.swap.coeff (X+n-x) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at h
    rw [s.unif.swap.coeff (X+n-m) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at h
    rw [show B.coeff (X+n-X) = B.weight n from by rw [show X+n-X = n by omega,Die.coeff_light s.hn]] at h
    have hA1 : A.indicator (X+n-n) = 0 := by
      refine Eq.trans (congrArg A.indicator ?_) (Die.indicator_light s.hX)
      omega
    rw [hA1] at h
    have hA3 : A.indicator (X+n-Y) = 0 := by
      refine Eq.trans (congrArg A.indicator ?_) (s.a1 _ s.hn)
      omega
    rw [hA3] at h
    rw [wl,wr] at h
    linarith only [h]
  · change B.indicator (m+Y-x) * A.weight x + (A.indicator (m+Y-r) * B.weight r + (A.indicator (m+Y-n) * B.weight n + (A.indicator (m+Y-y) * (1-A.weight x) + (A.weight m * (1-A.weight X) + (-1))))) = 0
    have h := s.equation s.hm s.hY
    rw [s.unif.swap.coeff (m+Y-x) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at h
    rw [show B.coeff (m+Y-m) = B.weight Y from by rw [show m+Y-m = Y by omega,Die.coeff_light s.hY]] at h
    rw [s.unif.swap.coeff (m+Y-X) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at h
    have hA3 : A.indicator (m+Y-Y) = 0 := by
      refine Eq.trans (congrArg A.indicator ?_) (Die.indicator_light s.hm)
      omega
    rw [hA3] at h
    have hB2 : B.indicator (m+Y-X) = 0 := by
      refine Eq.trans (congrArg B.indicator ?_) (s.b1 _ s.hm)
      omega
    rw [hB2] at h
    rw [wl,wr] at h
    linarith only [h]
  · change B.indicator (m+y-X) * A.weight X + (A.indicator (m+y-Y) * (1-A.weight X) + (A.indicator (m+y-r) * B.weight r + (A.indicator (m+y-n) * B.weight n + (A.weight m * (1-A.weight x) + (-1))))) = 0
    have h := s.equation s.hm s.hy
    rw [s.unif.swap.coeff (m+y-x) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at h
    rw [show B.coeff (m+y-m) = B.weight y from by rw [show m+y-m = y by omega,Die.coeff_light s.hy]] at h
    rw [s.unif.swap.coeff (m+y-X) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at h
    have hA0 : A.indicator (m+y-y) = 0 := by
      refine Eq.trans (congrArg A.indicator ?_) (Die.indicator_light s.hm)
      omega
    rw [hA0] at h
    have hB0 : B.indicator (m+y-x) = 0 := by
      refine Eq.trans (congrArg B.indicator ?_) (s.b0 _ s.hm)
      omega
    rw [hB0] at h
    rw [wl,wr] at h
    linarith only [h]
  · change B.indicator (x+r-X) * A.weight X + (B.indicator (x+r-m) * A.weight m + (A.indicator (x+r-Y) * (1-A.weight X) + (A.indicator (x+r-n) * B.weight n + (A.weight x * B.weight r + (-1))))) = 0
    have h := s.equation s.hx s.hr
    rw [show B.coeff (x+r-x) = B.weight r from by rw [show x+r-x = r by omega,Die.coeff_light s.hr]] at h
    rw [s.unif.swap.coeff (x+r-m) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at h
    rw [s.unif.swap.coeff (x+r-X) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at h
    have hA0 : A.indicator (x+r-y) = 0 := by
      refine Eq.trans (congrArg A.indicator ?_) (s.a0 _ s.hr)
      omega
    rw [hA0] at h
    have hA2 : A.indicator (x+r-r) = 0 := by
      refine Eq.trans (congrArg A.indicator ?_) (Die.indicator_light s.hx)
      omega
    rw [hA2] at h
    rw [wl,wr] at h
    linarith only [h]
  · change B.indicator (x+n-X) * A.weight X + (B.indicator (x+n-m) * A.weight m + (A.indicator (x+n-Y) * (1-A.weight X) + (A.indicator (x+n-r) * B.weight r + (A.weight x * B.weight n + (-1))))) = 0
    have h := s.equation s.hx s.hn
    rw [show B.coeff (x+n-x) = B.weight n from by rw [show x+n-x = n by omega,Die.coeff_light s.hn]] at h
    rw [s.unif.swap.coeff (x+n-m) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at h
    rw [s.unif.swap.coeff (x+n-X) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at h
    have hA0 : A.indicator (x+n-y) = 0 := by
      refine Eq.trans (congrArg A.indicator ?_) (s.a0 _ s.hn)
      omega
    rw [hA0] at h
    have hA1 : A.indicator (x+n-n) = 0 := by
      refine Eq.trans (congrArg A.indicator ?_) (Die.indicator_light s.hx)
      omega
    rw [hA1] at h
    rw [wl,wr] at h
    linarith only [h]
  · change B.indicator (X+y-m) * A.weight m + (A.indicator (X+y-r) * B.weight r + (A.indicator (X+y-n) * B.weight n + (A.weight X * (1-A.weight x) + (-1)))) = 0
    have h := s.equation s.hX s.hy
    rw [s.unif.swap.coeff (X+y-x) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at h
    rw [s.unif.swap.coeff (X+y-m) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at h
    rw [show B.coeff (X+y-X) = B.weight y from by rw [show X+y-X = y by omega,Die.coeff_light s.hy]] at h
    have hA0 : A.indicator (X+y-y) = 0 := by
      refine Eq.trans (congrArg A.indicator ?_) (Die.indicator_light s.hX)
      omega
    rw [hA0] at h
    have hA3 : A.indicator (X+y-Y) = 0 := by
      refine Eq.trans (congrArg A.indicator ?_) (s.a1 _ s.hy)
      omega
    rw [hA3] at h
    have hB0 : B.indicator (X+y-x) = 0 := by
      refine Eq.trans (congrArg B.indicator ?_) (s.b0 _ s.hX)
      omega
    rw [hB0] at h
    rw [wl,wr] at h
    linarith only [h]
  · change B.indicator (x+Y-m) * A.weight m + (A.indicator (x+Y-r) * B.weight r + (A.indicator (x+Y-n) * B.weight n + (A.weight x * (1-A.weight X) + (-1)))) = 0
    have h := s.equation s.hx s.hY
    rw [show B.coeff (x+Y-x) = B.weight Y from by rw [show x+Y-x = Y by omega,Die.coeff_light s.hY]] at h
    rw [s.unif.swap.coeff (x+Y-m) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at h
    rw [s.unif.swap.coeff (x+Y-X) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at h
    have hA0 : A.indicator (x+Y-y) = 0 := by
      refine Eq.trans (congrArg A.indicator ?_) (s.a0 _ s.hY)
      omega
    rw [hA0] at h
    have hA3 : A.indicator (x+Y-Y) = 0 := by
      refine Eq.trans (congrArg A.indicator ?_) (Die.indicator_light s.hx)
      omega
    rw [hA3] at h
    have hB2 : B.indicator (x+Y-X) = 0 := by
      refine Eq.trans (congrArg B.indicator ?_) (s.b1 _ s.hx)
      omega
    rw [hB2] at h
    rw [wl,wr] at h
    linarith only [h]

end ThreeFour
end Letac.Wide
