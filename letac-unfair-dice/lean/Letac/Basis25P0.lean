module

public import Letac.RowPattern25
public import Letac.TwoEnds
public import Letac.Atlas25P0

@[expose] public section
noncomputable section
namespace Letac.Wide
open Finset Grid

namespace TwoFive
variable {A B : Die} {x X y n r t Y : ℤ} (s : TwoFive A B x X y n r t Y)
include s

set_option maxHeartbeats 24000000
set_option maxRecDepth 4096


set_option linter.unusedVariables false in
theorem case0
    (e0 : x+n ≠ X+y)
    (e1 : x+r ≠ X+y)
    (e2 : x+t ≠ X+y)
    (e3 : x+r ≠ X+n)
    (e4 : x+t ≠ X+n)
    (e5 : x+Y ≠ X+n)
    (e6 : x+t ≠ X+r)
    (e7 : x+Y ≠ X+r)
    (e8 : x+Y ≠ X+t)
    : False := by
  have lxX := s.xX
  have lyn := s.yn
  have lnr := s.nr
  have lrt := s.rt
  have ltY := s.tY
  have spans := s.spans
  have wl : B.weight y = 1-A.weight x := by linarith only [s.left]
  have wr : B.weight Y = 1-A.weight X := by linarith only [s.right]
  apply w25p0end s.data (flags A B x X y n r t Y) (fun i ↦ bits _ _ _ _ _ _ _ _ _ i)
  · intro vs hvs
    simp only [w25p0direct,List.mem_cons,List.not_mem_nil,or_false] at hvs
    rcases hvs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · intro h
      have h0 : A.indicator (x+n-r) = 1 := h 18 (by decide)
      have h1 : B.indicator (x+t-X) = 1 := h 54 (by decide)
      have h2 : A.indicator (X+n-r) = 1 := h 88 (by decide)
      exact mixed_separate s.unif s.ht (by omega) h2 h1 h0
    · intro h
      have h0 : B.indicator (x+t-X) = 1 := h 54 (by decide)
      have h1 : A.indicator (X+n-t) = 1 := h 90 (by decide)
      exact Grid.separate s.unif s.hx s.hn (by omega) h1 h0
    · intro h
      have h0 : A.indicator (x+Y-n) = 1 := h 58 (by decide)
      have h1 : B.indicator (X+n-x) = 1 := h 94 (by decide)
      exact Grid.separate s.unif s.hX s.hY (by omega) h0 h1
    · intro h
      have h0 : A.indicator (x+r-Y) = 1 := h 36 (by decide)
      have h1 : B.indicator (X+Y-x) = 1 := h 136 (by decide)
      exact Grid.separate s.unif s.hX s.hr (by omega) h0 h1
    · intro h
      have h0 : B.indicator (x+y-X) = 1 := h 12 (by decide)
      have h1 : A.indicator (X+r-y) = 1 := h 98 (by decide)
      exact Grid.separate s.unif s.hx s.hr (by omega) h1 h0
    · intro h
      have h0 : A.indicator (x+r-t) = 1 := h 34 (by decide)
      have h1 : B.indicator (X+t-x) = 1 := h 122 (by decide)
      exact Grid.separate s.unif s.hX s.hr (by omega) h0 h1
    · intro h
      have h0 : A.indicator (x+n-r) = 1 := h 18 (by decide)
      have h1 : B.indicator (X+r-x) = 1 := h 108 (by decide)
      exact Grid.separate s.unif s.hX s.hn (by omega) h0 h1
    · intro h
      have h0 : A.indicator (x+t-n) = 1 := h 44 (by decide)
      have h1 : B.indicator (X+n-x) = 1 := h 94 (by decide)
      exact Grid.separate s.unif s.hX s.ht (by omega) h0 h1
    · intro h
      have h0 : B.indicator (x+r-X) = 1 := h 40 (by decide)
      have h1 : A.indicator (X+n-r) = 1 := h 88 (by decide)
      exact Grid.separate s.unif s.hx s.hn (by omega) h1 h0
    · intro h
      have h0 : A.indicator (x+t-Y) = 1 := h 50 (by decide)
      have h1 : B.indicator (X+Y-x) = 1 := h 136 (by decide)
      exact Grid.separate s.unif s.hX s.ht (by omega) h0 h1
    · intro h
      have h0 : B.indicator (x+y-X) = 1 := h 12 (by decide)
      have h1 : A.indicator (X+t-y) = 1 := h 112 (by decide)
      exact Grid.separate s.unif s.hx s.ht (by omega) h1 h0
    · intro h
      have h0 : A.indicator (x+n-t) = 1 := h 20 (by decide)
      have h1 : B.indicator (X+t-x) = 1 := h 122 (by decide)
      exact Grid.separate s.unif s.hX s.hn (by omega) h0 h1
    · intro h
      have h0 : A.indicator (x+t-r) = 1 := h 46 (by decide)
      have h1 : B.indicator (X+r-x) = 1 := h 108 (by decide)
      exact Grid.separate s.unif s.hX s.ht (by omega) h0 h1
    · intro h
      have h0 : A.indicator (x+r-n) = 1 := h 30 (by decide)
      have h1 : B.indicator (X+n-x) = 1 := h 94 (by decide)
      exact Grid.separate s.unif s.hX s.hr (by omega) h0 h1
    · intro h
      have h0 : B.indicator (x+t-X) = 1 := h 54 (by decide)
      have h1 : A.indicator (X+r-t) = 1 := h 104 (by decide)
      exact Grid.separate s.unif s.hx s.hr (by omega) h1 h0
    · intro h
      have h0 : A.indicator (x+n-t) = 1 := h 20 (by decide)
      have h1 : B.indicator (x+r-X) = 1 := h 40 (by decide)
      have h2 : A.indicator (X+n-t) = 1 := h 90 (by decide)
      exact mixed_separate s.unif s.hr (by omega) h2 h1 h0
    · intro h
      have h0 : B.indicator (x+y-X) = 1 := h 12 (by decide)
      have h1 : A.indicator (X+n-y) = 1 := h 84 (by decide)
      exact Grid.separate s.unif s.hx s.hn (by omega) h1 h0
    · intro h
      have h0 : A.indicator (x+r-t) = 1 := h 34 (by decide)
      have h1 : B.indicator (x+r-X) = 1 := h 40 (by decide)
      have h2 : B.indicator (x+t-X) = 1 := h 54 (by decide)
      exact mixed_separate s.unif.swap s.hx (by omega) h2 h0 h1
    · intro h
      have h0 := s.equation s.hx s.hy
      rw [show x+y-x = y by omega,Die.coeff_light s.hy,
        s.unif.swap.coeff (x+y-X) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega),
        show x+y-y = x by omega,Die.indicator_light s.hx] at h0
      have b1 : A.indicator (x+y-n) = 1 := h 2 (by decide)
      rw [b1] at h0
      have b2 : A.indicator (x+y-r) = 0 := by
        have he : 1 - A.indicator (x+y-r) = 1 := h 5 (by decide)
        linarith only [he]
      rw [b2] at h0
      have b3 : A.indicator (x+y-t) = 0 := by
        have he : 1 - A.indicator (x+y-t) = 1 := h 7 (by decide)
        linarith only [he]
      rw [b3] at h0
      have b4 : A.indicator (x+y-Y) = 0 := by
        have he : 1 - A.indicator (x+y-Y) = 1 := h 9 (by decide)
        linarith only [he]
      rw [b4] at h0
      have b6 : B.indicator (x+y-X) = 0 := by
        have he : 1 - B.indicator (x+y-X) = 1 := h 13 (by decide)
        linarith only [he]
      rw [b6] at h0
      have h4 := s.equation s.hx s.hY
      rw [show x+Y-x = Y by omega,Die.coeff_light s.hY,
        s.unif.swap.coeff (x+Y-X) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega),
        show x+Y-Y = x by omega,Die.indicator_light s.hx] at h4
      rw [s.a0 _ s.hY] at h4
      rw [show x+Y-X = Y+x-X by omega,s.b1 _ s.hx] at h4
      have b29 : A.indicator (x+Y-n) = 1 := h 58 (by decide)
      rw [b29] at h4
      have b30 : A.indicator (x+Y-r) = 0 := by
        have he : 1 - A.indicator (x+Y-r) = 1 := h 61 (by decide)
        linarith only [he]
      rw [b30] at h4
      have b31 : A.indicator (x+Y-t) = 0 := by
        have he : 1 - A.indicator (x+Y-t) = 1 := h 63 (by decide)
        linarith only [he]
      rw [b31] at h4
      have h1 := s.equation s.hx s.hn
      rw [show x+n-x = n by omega,Die.coeff_light s.hn,
        s.unif.swap.coeff (x+n-X) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega),
        show x+n-n = x by omega,Die.indicator_light s.hx] at h1
      rw [s.a0 _ s.hn] at h1
      have b9 : A.indicator (x+n-r) = 1 := h 18 (by decide)
      rw [b9] at h1
      have b10 : A.indicator (x+n-t) = 0 := by
        have he : 1 - A.indicator (x+n-t) = 1 := h 21 (by decide)
        linarith only [he]
      rw [b10] at h1
      have b11 : A.indicator (x+n-Y) = 1 := h 22 (by decide)
      rw [b11] at h1
      have b13 : B.indicator (x+n-X) = 0 := by
        have he : 1 - B.indicator (x+n-X) = 1 := h 27 (by decide)
        linarith only [he]
      rw [b13] at h1
      have h2 := s.equation s.hx s.hr
      rw [show x+r-x = r by omega,Die.coeff_light s.hr,
        s.unif.swap.coeff (x+r-X) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega),
        show x+r-r = x by omega,Die.indicator_light s.hx] at h2
      rw [s.a0 _ s.hr] at h2
      have b15 : A.indicator (x+r-n) = 1 := h 30 (by decide)
      rw [b15] at h2
      have b17 : A.indicator (x+r-t) = 1 := h 34 (by decide)
      rw [b17] at h2
      have b18 : A.indicator (x+r-Y) = 0 := by
        have he : 1 - A.indicator (x+r-Y) = 1 := h 37 (by decide)
        linarith only [he]
      rw [b18] at h2
      have b20 : B.indicator (x+r-X) = 0 := by
        have he : 1 - B.indicator (x+r-X) = 1 := h 41 (by decide)
        linarith only [he]
      rw [b20] at h2
      have h3 := s.equation s.hx s.ht
      rw [show x+t-x = t by omega,Die.coeff_light s.ht,
        s.unif.swap.coeff (x+t-X) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega),
        show x+t-t = x by omega,Die.indicator_light s.hx] at h3
      rw [s.a0 _ s.ht] at h3
      have b22 : A.indicator (x+t-n) = 1 := h 44 (by decide)
      rw [b22] at h3
      have b23 : A.indicator (x+t-r) = 1 := h 46 (by decide)
      rw [b23] at h3
      have b25 : A.indicator (x+t-Y) = 0 := by
        have he : 1 - A.indicator (x+t-Y) = 1 := h 51 (by decide)
        linarith only [he]
      rw [b25] at h3
      have b27 : B.indicator (x+t-X) = 0 := by
        have he : 1 - B.indicator (x+t-X) = 1 := h 55 (by decide)
        linarith only [he]
      rw [b27] at h3
      have uy : A.indicator (x+y+Y-n-y) = 1 := by
        rw [show x+y+Y-n-y = x+Y-n by omega,b29]
      have uY : A.indicator (x+y+Y-n-Y) = 1 := by
        rw [show x+y+Y-n-Y = x+y-n by omega,b1]
      have nox : x+y+Y-n-x ∉ B.light := by
        intro hu
        have hf := s.a0 _ hu
        rw [show x+(x+y+Y-n-x)-y = x+y+Y-n-y by omega,uy] at hf
        exact one_ne_zero hf
      have noX : x+y+Y-n-X ∉ B.light := by
        intro hu
        have hf := s.a1 _ hu
        rw [show X+(x+y+Y-n-X)-Y = x+y+Y-n-Y by omega,uY] at hf
        exact one_ne_zero hf
      have hv := s.expand _ (s.withUnit s.hy uy)
      rw [s.unif.swap.coeff _ nox,s.unif.swap.coeff _ noX,uy,uY] at hv
      refine bothEnds (d := B.weight n) (e := B.weight r) (g := B.weight t)
        (s.unif.fraction s.hx) (s.unif.swap.fraction s.hy).1 s.left s.right
        ?_ ?_ ?_ ?_ ?_ (B.indicator_cases (x+y+Y-n-x)) (B.indicator_cases (x+y+Y-n-X))
        (A.indicator_cases (x+y+Y-n-n)) (A.indicator_cases (x+y+Y-n-r))
        (A.indicator_cases (x+y+Y-n-t)) ?_
      · linarith only [h0]
      · linarith only [h4]
      · linarith only [h1]
      · linarith only [h2]
      · linarith only [h3]
      · linarith only [hv]
    · intro h
      have h0 : A.indicator (x+n-Y) = 1 := h 22 (by decide)
      have h1 : B.indicator (X+Y-x) = 1 := h 136 (by decide)
      exact Grid.separate s.unif s.hX s.hn (by omega) h0 h1
    · intro h
      have h0 := s.equation s.hx s.hy
      rw [show x+y-x = y by omega,Die.coeff_light s.hy,
        s.unif.swap.coeff (x+y-X) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega),
        show x+y-y = x by omega,Die.indicator_light s.hx] at h0
      have b1 : A.indicator (x+y-n) = 1 := h 2 (by decide)
      rw [b1] at h0
      have b2 : A.indicator (x+y-r) = 0 := by
        have he : 1 - A.indicator (x+y-r) = 1 := h 5 (by decide)
        linarith only [he]
      rw [b2] at h0
      have b3 : A.indicator (x+y-t) = 0 := by
        have he : 1 - A.indicator (x+y-t) = 1 := h 7 (by decide)
        linarith only [he]
      rw [b3] at h0
      have b4 : A.indicator (x+y-Y) = 0 := by
        have he : 1 - A.indicator (x+y-Y) = 1 := h 9 (by decide)
        linarith only [he]
      rw [b4] at h0
      have b6 : B.indicator (x+y-X) = 0 := by
        have he : 1 - B.indicator (x+y-X) = 1 := h 13 (by decide)
        linarith only [he]
      rw [b6] at h0
      have h4 := s.equation s.hx s.hY
      rw [show x+Y-x = Y by omega,Die.coeff_light s.hY,
        s.unif.swap.coeff (x+Y-X) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega),
        show x+Y-Y = x by omega,Die.indicator_light s.hx] at h4
      rw [s.a0 _ s.hY] at h4
      rw [show x+Y-X = Y+x-X by omega,s.b1 _ s.hx] at h4
      have b29 : A.indicator (x+Y-n) = 1 := h 58 (by decide)
      rw [b29] at h4
      have b30 : A.indicator (x+Y-r) = 0 := by
        have he : 1 - A.indicator (x+Y-r) = 1 := h 61 (by decide)
        linarith only [he]
      rw [b30] at h4
      have b31 : A.indicator (x+Y-t) = 0 := by
        have he : 1 - A.indicator (x+Y-t) = 1 := h 63 (by decide)
        linarith only [he]
      rw [b31] at h4
      have h1 := s.equation s.hx s.hn
      rw [show x+n-x = n by omega,Die.coeff_light s.hn,
        s.unif.swap.coeff (x+n-X) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega),
        show x+n-n = x by omega,Die.indicator_light s.hx] at h1
      rw [s.a0 _ s.hn] at h1
      have b9 : A.indicator (x+n-r) = 0 := by
        have he : 1 - A.indicator (x+n-r) = 1 := h 19 (by decide)
        linarith only [he]
      rw [b9] at h1
      have b10 : A.indicator (x+n-t) = 1 := h 20 (by decide)
      rw [b10] at h1
      have b11 : A.indicator (x+n-Y) = 1 := h 22 (by decide)
      rw [b11] at h1
      have b13 : B.indicator (x+n-X) = 0 := by
        have he : 1 - B.indicator (x+n-X) = 1 := h 27 (by decide)
        linarith only [he]
      rw [b13] at h1
      have h3 := s.equation s.hx s.ht
      rw [show x+t-x = t by omega,Die.coeff_light s.ht,
        s.unif.swap.coeff (x+t-X) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega),
        show x+t-t = x by omega,Die.indicator_light s.hx] at h3
      rw [s.a0 _ s.ht] at h3
      have b22 : A.indicator (x+t-n) = 1 := h 44 (by decide)
      rw [b22] at h3
      have b23 : A.indicator (x+t-r) = 1 := h 46 (by decide)
      rw [b23] at h3
      have b25 : A.indicator (x+t-Y) = 0 := by
        have he : 1 - A.indicator (x+t-Y) = 1 := h 51 (by decide)
        linarith only [he]
      rw [b25] at h3
      have b27 : B.indicator (x+t-X) = 0 := by
        have he : 1 - B.indicator (x+t-X) = 1 := h 55 (by decide)
        linarith only [he]
      rw [b27] at h3
      have h2 := s.equation s.hx s.hr
      rw [show x+r-x = r by omega,Die.coeff_light s.hr,
        s.unif.swap.coeff (x+r-X) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega),
        show x+r-r = x by omega,Die.indicator_light s.hx] at h2
      rw [s.a0 _ s.hr] at h2
      have b15 : A.indicator (x+r-n) = 1 := h 30 (by decide)
      rw [b15] at h2
      have b17 : A.indicator (x+r-t) = 1 := h 34 (by decide)
      rw [b17] at h2
      have b18 : A.indicator (x+r-Y) = 0 := by
        have he : 1 - A.indicator (x+r-Y) = 1 := h 37 (by decide)
        linarith only [he]
      rw [b18] at h2
      have b20 : B.indicator (x+r-X) = 0 := by
        have he : 1 - B.indicator (x+r-X) = 1 := h 41 (by decide)
        linarith only [he]
      rw [b20] at h2
      have uy : A.indicator (x+y+Y-n-y) = 1 := by
        rw [show x+y+Y-n-y = x+Y-n by omega,b29]
      have uY : A.indicator (x+y+Y-n-Y) = 1 := by
        rw [show x+y+Y-n-Y = x+y-n by omega,b1]
      have nox : x+y+Y-n-x ∉ B.light := by
        intro hu
        have hf := s.a0 _ hu
        rw [show x+(x+y+Y-n-x)-y = x+y+Y-n-y by omega,uy] at hf
        exact one_ne_zero hf
      have noX : x+y+Y-n-X ∉ B.light := by
        intro hu
        have hf := s.a1 _ hu
        rw [show X+(x+y+Y-n-X)-Y = x+y+Y-n-Y by omega,uY] at hf
        exact one_ne_zero hf
      have hv := s.expand _ (s.withUnit s.hy uy)
      rw [s.unif.swap.coeff _ nox,s.unif.swap.coeff _ noX,uy,uY] at hv
      refine bothEnds (d := B.weight n) (e := B.weight t) (g := B.weight r)
        (s.unif.fraction s.hx) (s.unif.swap.fraction s.hy).1 s.left s.right
        ?_ ?_ ?_ ?_ ?_ (B.indicator_cases (x+y+Y-n-x)) (B.indicator_cases (x+y+Y-n-X))
        (A.indicator_cases (x+y+Y-n-n)) (A.indicator_cases (x+y+Y-n-t))
        (A.indicator_cases (x+y+Y-n-r)) ?_
      · linarith only [h0]
      · linarith only [h4]
      · linarith only [h1]
      · linarith only [h3]
      · linarith only [h2]
      · linarith only [hv]
    · intro h
      have h0 : B.indicator (x+n-X) = 1 := h 26 (by decide)
      have h1 : A.indicator (X+y-n) = 1 := h 72 (by decide)
      exact Grid.separate s.unif s.hx s.hy (by omega) h1 h0
    · intro h
      have h0 : B.indicator (x+r-X) = 1 := h 40 (by decide)
      have h1 : A.indicator (X+y-r) = 1 := h 74 (by decide)
      exact Grid.separate s.unif s.hx s.hy (by omega) h1 h0
    · intro h
      have h0 : B.indicator (x+n-X) = 1 := h 26 (by decide)
      have h1 : A.indicator (X+r-n) = 1 := h 100 (by decide)
      exact Grid.separate s.unif s.hx s.hr (by omega) h1 h0
    · intro h
      have h0 : A.indicator (x+t-n) = 1 := h 44 (by decide)
      have h1 : B.indicator (x+t-X) = 1 := h 54 (by decide)
      have h2 : A.indicator (X+y-n) = 1 := h 72 (by decide)
      exact mixed_separate s.unif s.hy (by omega) h2 h1 h0
    · intro h
      have h0 : A.indicator (x+t-r) = 1 := h 46 (by decide)
      have h1 : B.indicator (x+t-X) = 1 := h 54 (by decide)
      have h2 : A.indicator (X+y-r) = 1 := h 74 (by decide)
      exact mixed_separate s.unif s.hy (by omega) h2 h1 h0
    · intro h
      have h0 : B.indicator (x+t-X) = 1 := h 54 (by decide)
      have h1 : A.indicator (X+y-t) = 1 := h 76 (by decide)
      exact Grid.separate s.unif s.hx s.hy (by omega) h1 h0
    · intro h
      have h0 : A.indicator (x+n-r) = 1 := h 18 (by decide)
      have h1 : B.indicator (x+n-X) = 1 := h 26 (by decide)
      have h2 : B.indicator (x+r-X) = 1 := h 40 (by decide)
      exact mixed_separate s.unif.swap s.hx (by omega) h2 h0 h1
    · intro h
      have h0 : A.indicator (x+r-n) = 1 := h 30 (by decide)
      have h1 : B.indicator (x+r-X) = 1 := h 40 (by decide)
      have h2 : A.indicator (X+y-n) = 1 := h 72 (by decide)
      exact mixed_separate s.unif s.hy (by omega) h2 h1 h0
    · intro h
      have h0 : A.indicator (x+r-t) = 1 := h 34 (by decide)
      have h1 : B.indicator (x+r-X) = 1 := h 40 (by decide)
      have h2 : A.indicator (X+y-t) = 1 := h 76 (by decide)
      exact mixed_separate s.unif s.hy (by omega) h2 h1 h0
    · intro h
      have h0 : A.indicator (x+n-r) = 1 := h 18 (by decide)
      have h1 : B.indicator (x+n-X) = 1 := h 26 (by decide)
      have h2 : A.indicator (X+y-r) = 1 := h 74 (by decide)
      exact mixed_separate s.unif s.hy (by omega) h2 h1 h0
    · intro h
      have h0 : A.indicator (x+n-t) = 1 := h 20 (by decide)
      have h1 : B.indicator (x+n-X) = 1 := h 26 (by decide)
      have h2 : A.indicator (X+y-t) = 1 := h 76 (by decide)
      exact mixed_separate s.unif s.hy (by omega) h2 h1 h0
    · intro h
      have h0 : A.indicator (x+Y-r) = 1 := h 60 (by decide)
      have h1 : B.indicator (X+r-x) = 1 := h 108 (by decide)
      exact Grid.separate s.unif s.hX s.hY (by omega) h0 h1
    · intro h
      have h0 := s.equation s.hx s.hy
      rw [show x+y-x = y by omega,Die.coeff_light s.hy,
        s.unif.swap.coeff (x+y-X) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega),
        show x+y-y = x by omega,Die.indicator_light s.hx] at h0
      have b1 : A.indicator (x+y-n) = 0 := by
        have he : 1 - A.indicator (x+y-n) = 1 := h 3 (by decide)
        linarith only [he]
      rw [b1] at h0
      have b2 : A.indicator (x+y-r) = 1 := h 4 (by decide)
      rw [b2] at h0
      have b3 : A.indicator (x+y-t) = 0 := by
        have he : 1 - A.indicator (x+y-t) = 1 := h 7 (by decide)
        linarith only [he]
      rw [b3] at h0
      have b4 : A.indicator (x+y-Y) = 0 := by
        have he : 1 - A.indicator (x+y-Y) = 1 := h 9 (by decide)
        linarith only [he]
      rw [b4] at h0
      have b6 : B.indicator (x+y-X) = 0 := by
        have he : 1 - B.indicator (x+y-X) = 1 := h 13 (by decide)
        linarith only [he]
      rw [b6] at h0
      have h4 := s.equation s.hx s.hY
      rw [show x+Y-x = Y by omega,Die.coeff_light s.hY,
        s.unif.swap.coeff (x+Y-X) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega),
        show x+Y-Y = x by omega,Die.indicator_light s.hx] at h4
      rw [s.a0 _ s.hY] at h4
      rw [show x+Y-X = Y+x-X by omega,s.b1 _ s.hx] at h4
      have b29 : A.indicator (x+Y-n) = 0 := by
        have he : 1 - A.indicator (x+Y-n) = 1 := h 59 (by decide)
        linarith only [he]
      rw [b29] at h4
      have b30 : A.indicator (x+Y-r) = 1 := h 60 (by decide)
      rw [b30] at h4
      have b31 : A.indicator (x+Y-t) = 0 := by
        have he : 1 - A.indicator (x+Y-t) = 1 := h 63 (by decide)
        linarith only [he]
      rw [b31] at h4
      have h2 := s.equation s.hx s.hr
      rw [show x+r-x = r by omega,Die.coeff_light s.hr,
        s.unif.swap.coeff (x+r-X) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega),
        show x+r-r = x by omega,Die.indicator_light s.hx] at h2
      rw [s.a0 _ s.hr] at h2
      have b15 : A.indicator (x+r-n) = 1 := h 30 (by decide)
      rw [b15] at h2
      have b17 : A.indicator (x+r-t) = 0 := by
        have he : 1 - A.indicator (x+r-t) = 1 := h 35 (by decide)
        linarith only [he]
      rw [b17] at h2
      have b18 : A.indicator (x+r-Y) = 1 := h 36 (by decide)
      rw [b18] at h2
      have b20 : B.indicator (x+r-X) = 0 := by
        have he : 1 - B.indicator (x+r-X) = 1 := h 41 (by decide)
        linarith only [he]
      rw [b20] at h2
      have h1 := s.equation s.hx s.hn
      rw [show x+n-x = n by omega,Die.coeff_light s.hn,
        s.unif.swap.coeff (x+n-X) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega),
        show x+n-n = x by omega,Die.indicator_light s.hx] at h1
      rw [s.a0 _ s.hn] at h1
      have b9 : A.indicator (x+n-r) = 1 := h 18 (by decide)
      rw [b9] at h1
      have b10 : A.indicator (x+n-t) = 1 := h 20 (by decide)
      rw [b10] at h1
      have b11 : A.indicator (x+n-Y) = 0 := by
        have he : 1 - A.indicator (x+n-Y) = 1 := h 23 (by decide)
        linarith only [he]
      rw [b11] at h1
      have b13 : B.indicator (x+n-X) = 0 := by
        have he : 1 - B.indicator (x+n-X) = 1 := h 27 (by decide)
        linarith only [he]
      rw [b13] at h1
      have h3 := s.equation s.hx s.ht
      rw [show x+t-x = t by omega,Die.coeff_light s.ht,
        s.unif.swap.coeff (x+t-X) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega),
        show x+t-t = x by omega,Die.indicator_light s.hx] at h3
      rw [s.a0 _ s.ht] at h3
      have b22 : A.indicator (x+t-n) = 1 := h 44 (by decide)
      rw [b22] at h3
      have b23 : A.indicator (x+t-r) = 1 := h 46 (by decide)
      rw [b23] at h3
      have b25 : A.indicator (x+t-Y) = 0 := by
        have he : 1 - A.indicator (x+t-Y) = 1 := h 51 (by decide)
        linarith only [he]
      rw [b25] at h3
      have b27 : B.indicator (x+t-X) = 0 := by
        have he : 1 - B.indicator (x+t-X) = 1 := h 55 (by decide)
        linarith only [he]
      rw [b27] at h3
      have uy : A.indicator (x+y+Y-r-y) = 1 := by
        rw [show x+y+Y-r-y = x+Y-r by omega,b30]
      have uY : A.indicator (x+y+Y-r-Y) = 1 := by
        rw [show x+y+Y-r-Y = x+y-r by omega,b2]
      have nox : x+y+Y-r-x ∉ B.light := by
        intro hu
        have hf := s.a0 _ hu
        rw [show x+(x+y+Y-r-x)-y = x+y+Y-r-y by omega,uy] at hf
        exact one_ne_zero hf
      have noX : x+y+Y-r-X ∉ B.light := by
        intro hu
        have hf := s.a1 _ hu
        rw [show X+(x+y+Y-r-X)-Y = x+y+Y-r-Y by omega,uY] at hf
        exact one_ne_zero hf
      have hv := s.expand _ (s.withUnit s.hy uy)
      rw [s.unif.swap.coeff _ nox,s.unif.swap.coeff _ noX,uy,uY] at hv
      refine bothEnds (d := B.weight r) (e := B.weight n) (g := B.weight t)
        (s.unif.fraction s.hx) (s.unif.swap.fraction s.hy).1 s.left s.right
        ?_ ?_ ?_ ?_ ?_ (B.indicator_cases (x+y+Y-r-x)) (B.indicator_cases (x+y+Y-r-X))
        (A.indicator_cases (x+y+Y-r-r)) (A.indicator_cases (x+y+Y-r-n))
        (A.indicator_cases (x+y+Y-r-t)) ?_
      · linarith only [h0]
      · linarith only [h4]
      · linarith only [h2]
      · linarith only [h1]
      · linarith only [h3]
      · linarith only [hv]
    · intro h
      have h0 := s.equation s.hx s.hy
      rw [show x+y-x = y by omega,Die.coeff_light s.hy,
        s.unif.swap.coeff (x+y-X) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega),
        show x+y-y = x by omega,Die.indicator_light s.hx] at h0
      have b1 : A.indicator (x+y-n) = 0 := by
        have he : 1 - A.indicator (x+y-n) = 1 := h 3 (by decide)
        linarith only [he]
      rw [b1] at h0
      have b2 : A.indicator (x+y-r) = 1 := h 4 (by decide)
      rw [b2] at h0
      have b3 : A.indicator (x+y-t) = 0 := by
        have he : 1 - A.indicator (x+y-t) = 1 := h 7 (by decide)
        linarith only [he]
      rw [b3] at h0
      have b4 : A.indicator (x+y-Y) = 0 := by
        have he : 1 - A.indicator (x+y-Y) = 1 := h 9 (by decide)
        linarith only [he]
      rw [b4] at h0
      have b6 : B.indicator (x+y-X) = 0 := by
        have he : 1 - B.indicator (x+y-X) = 1 := h 13 (by decide)
        linarith only [he]
      rw [b6] at h0
      have h4 := s.equation s.hx s.hY
      rw [show x+Y-x = Y by omega,Die.coeff_light s.hY,
        s.unif.swap.coeff (x+Y-X) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega),
        show x+Y-Y = x by omega,Die.indicator_light s.hx] at h4
      rw [s.a0 _ s.hY] at h4
      rw [show x+Y-X = Y+x-X by omega,s.b1 _ s.hx] at h4
      have b29 : A.indicator (x+Y-n) = 0 := by
        have he : 1 - A.indicator (x+Y-n) = 1 := h 59 (by decide)
        linarith only [he]
      rw [b29] at h4
      have b30 : A.indicator (x+Y-r) = 1 := h 60 (by decide)
      rw [b30] at h4
      have b31 : A.indicator (x+Y-t) = 0 := by
        have he : 1 - A.indicator (x+Y-t) = 1 := h 63 (by decide)
        linarith only [he]
      rw [b31] at h4
      have h2 := s.equation s.hx s.hr
      rw [show x+r-x = r by omega,Die.coeff_light s.hr,
        s.unif.swap.coeff (x+r-X) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega),
        show x+r-r = x by omega,Die.indicator_light s.hx] at h2
      rw [s.a0 _ s.hr] at h2
      have b15 : A.indicator (x+r-n) = 0 := by
        have he : 1 - A.indicator (x+r-n) = 1 := h 31 (by decide)
        linarith only [he]
      rw [b15] at h2
      have b17 : A.indicator (x+r-t) = 1 := h 34 (by decide)
      rw [b17] at h2
      have b18 : A.indicator (x+r-Y) = 1 := h 36 (by decide)
      rw [b18] at h2
      have b20 : B.indicator (x+r-X) = 0 := by
        have he : 1 - B.indicator (x+r-X) = 1 := h 41 (by decide)
        linarith only [he]
      rw [b20] at h2
      have h3 := s.equation s.hx s.ht
      rw [show x+t-x = t by omega,Die.coeff_light s.ht,
        s.unif.swap.coeff (x+t-X) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega),
        show x+t-t = x by omega,Die.indicator_light s.hx] at h3
      rw [s.a0 _ s.ht] at h3
      have b22 : A.indicator (x+t-n) = 1 := h 44 (by decide)
      rw [b22] at h3
      have b23 : A.indicator (x+t-r) = 1 := h 46 (by decide)
      rw [b23] at h3
      have b25 : A.indicator (x+t-Y) = 0 := by
        have he : 1 - A.indicator (x+t-Y) = 1 := h 51 (by decide)
        linarith only [he]
      rw [b25] at h3
      have b27 : B.indicator (x+t-X) = 0 := by
        have he : 1 - B.indicator (x+t-X) = 1 := h 55 (by decide)
        linarith only [he]
      rw [b27] at h3
      have h1 := s.equation s.hx s.hn
      rw [show x+n-x = n by omega,Die.coeff_light s.hn,
        s.unif.swap.coeff (x+n-X) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega),
        show x+n-n = x by omega,Die.indicator_light s.hx] at h1
      rw [s.a0 _ s.hn] at h1
      have b9 : A.indicator (x+n-r) = 1 := h 18 (by decide)
      rw [b9] at h1
      have b10 : A.indicator (x+n-t) = 1 := h 20 (by decide)
      rw [b10] at h1
      have b11 : A.indicator (x+n-Y) = 0 := by
        have he : 1 - A.indicator (x+n-Y) = 1 := h 23 (by decide)
        linarith only [he]
      rw [b11] at h1
      have b13 : B.indicator (x+n-X) = 0 := by
        have he : 1 - B.indicator (x+n-X) = 1 := h 27 (by decide)
        linarith only [he]
      rw [b13] at h1
      have uy : A.indicator (x+y+Y-r-y) = 1 := by
        rw [show x+y+Y-r-y = x+Y-r by omega,b30]
      have uY : A.indicator (x+y+Y-r-Y) = 1 := by
        rw [show x+y+Y-r-Y = x+y-r by omega,b2]
      have nox : x+y+Y-r-x ∉ B.light := by
        intro hu
        have hf := s.a0 _ hu
        rw [show x+(x+y+Y-r-x)-y = x+y+Y-r-y by omega,uy] at hf
        exact one_ne_zero hf
      have noX : x+y+Y-r-X ∉ B.light := by
        intro hu
        have hf := s.a1 _ hu
        rw [show X+(x+y+Y-r-X)-Y = x+y+Y-r-Y by omega,uY] at hf
        exact one_ne_zero hf
      have hv := s.expand _ (s.withUnit s.hy uy)
      rw [s.unif.swap.coeff _ nox,s.unif.swap.coeff _ noX,uy,uY] at hv
      refine bothEnds (d := B.weight r) (e := B.weight t) (g := B.weight n)
        (s.unif.fraction s.hx) (s.unif.swap.fraction s.hy).1 s.left s.right
        ?_ ?_ ?_ ?_ ?_ (B.indicator_cases (x+y+Y-r-x)) (B.indicator_cases (x+y+Y-r-X))
        (A.indicator_cases (x+y+Y-r-r)) (A.indicator_cases (x+y+Y-r-t))
        (A.indicator_cases (x+y+Y-r-n)) ?_
      · linarith only [h0]
      · linarith only [h4]
      · linarith only [h2]
      · linarith only [h3]
      · linarith only [h1]
      · linarith only [hv]
    · intro h
      have h0 : B.indicator (x+n-X) = 1 := h 26 (by decide)
      have h1 : A.indicator (x+r-t) = 1 := h 34 (by decide)
      have h2 : A.indicator (X+r-t) = 1 := h 104 (by decide)
      exact mixed_separate s.unif s.hn (by omega) h2 h0 h1
    · intro h
      have h0 : A.indicator (x+n-t) = 1 := h 20 (by decide)
      have h1 : B.indicator (x+n-X) = 1 := h 26 (by decide)
      have h2 : A.indicator (X+n-t) = 1 := h 90 (by decide)
      exact mixed_separate s.unif s.hn (by omega) h2 h1 h0
    · intro h
      have h0 : A.indicator (x+n-t) = 1 := h 20 (by decide)
      have h1 : B.indicator (x+n-X) = 1 := h 26 (by decide)
      have h2 : B.indicator (x+t-X) = 1 := h 54 (by decide)
      exact mixed_separate s.unif.swap s.hx (by omega) h2 h0 h1
    · intro h
      have h0 : A.indicator (x+r-t) = 1 := h 34 (by decide)
      have h1 : A.indicator (X+n-t) = 1 := h 90 (by decide)
      have h2 : B.indicator (X+n-x) = 1 := h 94 (by decide)
      exact mixed_separate s.unif s.hr (by omega) h0 h2 h1
    · intro h
      have h0 : A.indicator (x+n-r) = 1 := h 18 (by decide)
      have h1 : A.indicator (x+n-t) = 1 := h 20 (by decide)
      have h2 : B.indicator (x+r-X) = 1 := h 40 (by decide)
      have h3 : B.indicator (x+t-X) = 1 := h 54 (by decide)
      exact units_separate s.unif (by omega) (by omega) h0 h2 h1 h3
    · intro h
      have h0 : B.indicator (x+r-X) = 1 := h 40 (by decide)
      have h1 : A.indicator (X+t-r) = 1 := h 116 (by decide)
      exact Grid.separate s.unif s.hx s.ht (by omega) h1 h0
    · intro h
      have h0 : B.indicator (x+n-X) = 1 := h 26 (by decide)
      have h1 : A.indicator (x+r-n) = 1 := h 30 (by decide)
      have h2 : A.indicator (x+r-t) = 1 := h 34 (by decide)
      have h3 : B.indicator (x+t-X) = 1 := h 54 (by decide)
      exact units_separate s.unif (by omega) (by omega) h1 h0 h2 h3
    · intro h
      have h0 : B.indicator (x+n-X) = 1 := h 26 (by decide)
      have h1 : A.indicator (X+t-n) = 1 := h 114 (by decide)
      exact Grid.separate s.unif s.hx s.ht (by omega) h1 h0
    · intro h
      have h0 : A.indicator (x+y-Y) = 1 := h 8 (by decide)
      have h1 : B.indicator (X+Y-x) = 1 := h 136 (by decide)
      exact Grid.separate s.unif s.hX s.hy (by omega) h0 h1
    · intro h
      have h0 : B.indicator (x+n-X) = 1 := h 26 (by decide)
      have h1 : B.indicator (x+r-X) = 1 := h 40 (by decide)
      have h2 : A.indicator (x+Y-n) = 1 := h 58 (by decide)
      have h3 : A.indicator (x+Y-r) = 1 := h 60 (by decide)
      exact units_separate s.unif (by omega) (by omega) h2 h0 h3 h1
    · intro h
      have h0 : A.indicator (x+n-r) = 1 := h 18 (by decide)
      have h1 : B.indicator (x+n-X) = 1 := h 26 (by decide)
      have h2 : A.indicator (X+n-r) = 1 := h 88 (by decide)
      exact mixed_separate s.unif s.hn (by omega) h2 h1 h0
    · intro h
      have h0 : A.indicator (x+t-r) = 1 := h 46 (by decide)
      have h1 : A.indicator (X+n-r) = 1 := h 88 (by decide)
      have h2 : B.indicator (X+n-x) = 1 := h 94 (by decide)
      exact mixed_separate s.unif s.ht (by omega) h0 h2 h1
    · intro h
      have h0 : A.indicator (x+Y-t) = 1 := h 62 (by decide)
      have h1 : B.indicator (X+t-x) = 1 := h 122 (by decide)
      exact Grid.separate s.unif s.hX s.hY (by omega) h0 h1
    · intro h
      have h0 := s.equation s.hx s.hy
      rw [show x+y-x = y by omega,Die.coeff_light s.hy,
        s.unif.swap.coeff (x+y-X) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega),
        show x+y-y = x by omega,Die.indicator_light s.hx] at h0
      have b1 : A.indicator (x+y-n) = 0 := by
        have he : 1 - A.indicator (x+y-n) = 1 := h 3 (by decide)
        linarith only [he]
      rw [b1] at h0
      have b2 : A.indicator (x+y-r) = 0 := by
        have he : 1 - A.indicator (x+y-r) = 1 := h 5 (by decide)
        linarith only [he]
      rw [b2] at h0
      have b3 : A.indicator (x+y-t) = 1 := h 6 (by decide)
      rw [b3] at h0
      have b4 : A.indicator (x+y-Y) = 0 := by
        have he : 1 - A.indicator (x+y-Y) = 1 := h 9 (by decide)
        linarith only [he]
      rw [b4] at h0
      have b6 : B.indicator (x+y-X) = 0 := by
        have he : 1 - B.indicator (x+y-X) = 1 := h 13 (by decide)
        linarith only [he]
      rw [b6] at h0
      have h4 := s.equation s.hx s.hY
      rw [show x+Y-x = Y by omega,Die.coeff_light s.hY,
        s.unif.swap.coeff (x+Y-X) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega),
        show x+Y-Y = x by omega,Die.indicator_light s.hx] at h4
      rw [s.a0 _ s.hY] at h4
      rw [show x+Y-X = Y+x-X by omega,s.b1 _ s.hx] at h4
      have b29 : A.indicator (x+Y-n) = 0 := by
        have he : 1 - A.indicator (x+Y-n) = 1 := h 59 (by decide)
        linarith only [he]
      rw [b29] at h4
      have b30 : A.indicator (x+Y-r) = 0 := by
        have he : 1 - A.indicator (x+Y-r) = 1 := h 61 (by decide)
        linarith only [he]
      rw [b30] at h4
      have b31 : A.indicator (x+Y-t) = 1 := h 62 (by decide)
      rw [b31] at h4
      have h3 := s.equation s.hx s.ht
      rw [show x+t-x = t by omega,Die.coeff_light s.ht,
        s.unif.swap.coeff (x+t-X) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega),
        show x+t-t = x by omega,Die.indicator_light s.hx] at h3
      rw [s.a0 _ s.ht] at h3
      have b22 : A.indicator (x+t-n) = 1 := h 44 (by decide)
      rw [b22] at h3
      have b23 : A.indicator (x+t-r) = 0 := by
        have he : 1 - A.indicator (x+t-r) = 1 := h 47 (by decide)
        linarith only [he]
      rw [b23] at h3
      have b25 : A.indicator (x+t-Y) = 1 := h 50 (by decide)
      rw [b25] at h3
      have b27 : B.indicator (x+t-X) = 0 := by
        have he : 1 - B.indicator (x+t-X) = 1 := h 55 (by decide)
        linarith only [he]
      rw [b27] at h3
      have h1 := s.equation s.hx s.hn
      rw [show x+n-x = n by omega,Die.coeff_light s.hn,
        s.unif.swap.coeff (x+n-X) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega),
        show x+n-n = x by omega,Die.indicator_light s.hx] at h1
      rw [s.a0 _ s.hn] at h1
      have b9 : A.indicator (x+n-r) = 1 := h 18 (by decide)
      rw [b9] at h1
      have b10 : A.indicator (x+n-t) = 1 := h 20 (by decide)
      rw [b10] at h1
      have b11 : A.indicator (x+n-Y) = 0 := by
        have he : 1 - A.indicator (x+n-Y) = 1 := h 23 (by decide)
        linarith only [he]
      rw [b11] at h1
      have b13 : B.indicator (x+n-X) = 0 := by
        have he : 1 - B.indicator (x+n-X) = 1 := h 27 (by decide)
        linarith only [he]
      rw [b13] at h1
      have h2 := s.equation s.hx s.hr
      rw [show x+r-x = r by omega,Die.coeff_light s.hr,
        s.unif.swap.coeff (x+r-X) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega),
        show x+r-r = x by omega,Die.indicator_light s.hx] at h2
      rw [s.a0 _ s.hr] at h2
      have b15 : A.indicator (x+r-n) = 1 := h 30 (by decide)
      rw [b15] at h2
      have b17 : A.indicator (x+r-t) = 1 := h 34 (by decide)
      rw [b17] at h2
      have b18 : A.indicator (x+r-Y) = 0 := by
        have he : 1 - A.indicator (x+r-Y) = 1 := h 37 (by decide)
        linarith only [he]
      rw [b18] at h2
      have b20 : B.indicator (x+r-X) = 0 := by
        have he : 1 - B.indicator (x+r-X) = 1 := h 41 (by decide)
        linarith only [he]
      rw [b20] at h2
      have uy : A.indicator (x+y+Y-t-y) = 1 := by
        rw [show x+y+Y-t-y = x+Y-t by omega,b31]
      have uY : A.indicator (x+y+Y-t-Y) = 1 := by
        rw [show x+y+Y-t-Y = x+y-t by omega,b3]
      have nox : x+y+Y-t-x ∉ B.light := by
        intro hu
        have hf := s.a0 _ hu
        rw [show x+(x+y+Y-t-x)-y = x+y+Y-t-y by omega,uy] at hf
        exact one_ne_zero hf
      have noX : x+y+Y-t-X ∉ B.light := by
        intro hu
        have hf := s.a1 _ hu
        rw [show X+(x+y+Y-t-X)-Y = x+y+Y-t-Y by omega,uY] at hf
        exact one_ne_zero hf
      have hv := s.expand _ (s.withUnit s.hy uy)
      rw [s.unif.swap.coeff _ nox,s.unif.swap.coeff _ noX,uy,uY] at hv
      refine bothEnds (d := B.weight t) (e := B.weight n) (g := B.weight r)
        (s.unif.fraction s.hx) (s.unif.swap.fraction s.hy).1 s.left s.right
        ?_ ?_ ?_ ?_ ?_ (B.indicator_cases (x+y+Y-t-x)) (B.indicator_cases (x+y+Y-t-X))
        (A.indicator_cases (x+y+Y-t-t)) (A.indicator_cases (x+y+Y-t-n))
        (A.indicator_cases (x+y+Y-t-r)) ?_
      · linarith only [h0]
      · linarith only [h4]
      · linarith only [h3]
      · linarith only [h1]
      · linarith only [h2]
      · linarith only [hv]
    · intro h
      have h0 := s.equation s.hx s.hy
      rw [show x+y-x = y by omega,Die.coeff_light s.hy,
        s.unif.swap.coeff (x+y-X) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega),
        show x+y-y = x by omega,Die.indicator_light s.hx] at h0
      have b1 : A.indicator (x+y-n) = 0 := by
        have he : 1 - A.indicator (x+y-n) = 1 := h 3 (by decide)
        linarith only [he]
      rw [b1] at h0
      have b2 : A.indicator (x+y-r) = 0 := by
        have he : 1 - A.indicator (x+y-r) = 1 := h 5 (by decide)
        linarith only [he]
      rw [b2] at h0
      have b3 : A.indicator (x+y-t) = 1 := h 6 (by decide)
      rw [b3] at h0
      have b4 : A.indicator (x+y-Y) = 0 := by
        have he : 1 - A.indicator (x+y-Y) = 1 := h 9 (by decide)
        linarith only [he]
      rw [b4] at h0
      have b6 : B.indicator (x+y-X) = 0 := by
        have he : 1 - B.indicator (x+y-X) = 1 := h 13 (by decide)
        linarith only [he]
      rw [b6] at h0
      have h4 := s.equation s.hx s.hY
      rw [show x+Y-x = Y by omega,Die.coeff_light s.hY,
        s.unif.swap.coeff (x+Y-X) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega),
        show x+Y-Y = x by omega,Die.indicator_light s.hx] at h4
      rw [s.a0 _ s.hY] at h4
      rw [show x+Y-X = Y+x-X by omega,s.b1 _ s.hx] at h4
      have b29 : A.indicator (x+Y-n) = 0 := by
        have he : 1 - A.indicator (x+Y-n) = 1 := h 59 (by decide)
        linarith only [he]
      rw [b29] at h4
      have b30 : A.indicator (x+Y-r) = 0 := by
        have he : 1 - A.indicator (x+Y-r) = 1 := h 61 (by decide)
        linarith only [he]
      rw [b30] at h4
      have b31 : A.indicator (x+Y-t) = 1 := h 62 (by decide)
      rw [b31] at h4
      have h3 := s.equation s.hx s.ht
      rw [show x+t-x = t by omega,Die.coeff_light s.ht,
        s.unif.swap.coeff (x+t-X) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega),
        show x+t-t = x by omega,Die.indicator_light s.hx] at h3
      rw [s.a0 _ s.ht] at h3
      have b22 : A.indicator (x+t-n) = 0 := by
        have he : 1 - A.indicator (x+t-n) = 1 := h 45 (by decide)
        linarith only [he]
      rw [b22] at h3
      have b23 : A.indicator (x+t-r) = 1 := h 46 (by decide)
      rw [b23] at h3
      have b25 : A.indicator (x+t-Y) = 1 := h 50 (by decide)
      rw [b25] at h3
      have b27 : B.indicator (x+t-X) = 0 := by
        have he : 1 - B.indicator (x+t-X) = 1 := h 55 (by decide)
        linarith only [he]
      rw [b27] at h3
      have h2 := s.equation s.hx s.hr
      rw [show x+r-x = r by omega,Die.coeff_light s.hr,
        s.unif.swap.coeff (x+r-X) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega),
        show x+r-r = x by omega,Die.indicator_light s.hx] at h2
      rw [s.a0 _ s.hr] at h2
      have b15 : A.indicator (x+r-n) = 1 := h 30 (by decide)
      rw [b15] at h2
      have b17 : A.indicator (x+r-t) = 1 := h 34 (by decide)
      rw [b17] at h2
      have b18 : A.indicator (x+r-Y) = 0 := by
        have he : 1 - A.indicator (x+r-Y) = 1 := h 37 (by decide)
        linarith only [he]
      rw [b18] at h2
      have b20 : B.indicator (x+r-X) = 0 := by
        have he : 1 - B.indicator (x+r-X) = 1 := h 41 (by decide)
        linarith only [he]
      rw [b20] at h2
      have h1 := s.equation s.hx s.hn
      rw [show x+n-x = n by omega,Die.coeff_light s.hn,
        s.unif.swap.coeff (x+n-X) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega),
        show x+n-n = x by omega,Die.indicator_light s.hx] at h1
      rw [s.a0 _ s.hn] at h1
      have b9 : A.indicator (x+n-r) = 1 := h 18 (by decide)
      rw [b9] at h1
      have b10 : A.indicator (x+n-t) = 1 := h 20 (by decide)
      rw [b10] at h1
      have b11 : A.indicator (x+n-Y) = 0 := by
        have he : 1 - A.indicator (x+n-Y) = 1 := h 23 (by decide)
        linarith only [he]
      rw [b11] at h1
      have b13 : B.indicator (x+n-X) = 0 := by
        have he : 1 - B.indicator (x+n-X) = 1 := h 27 (by decide)
        linarith only [he]
      rw [b13] at h1
      have uy : A.indicator (x+y+Y-t-y) = 1 := by
        rw [show x+y+Y-t-y = x+Y-t by omega,b31]
      have uY : A.indicator (x+y+Y-t-Y) = 1 := by
        rw [show x+y+Y-t-Y = x+y-t by omega,b3]
      have nox : x+y+Y-t-x ∉ B.light := by
        intro hu
        have hf := s.a0 _ hu
        rw [show x+(x+y+Y-t-x)-y = x+y+Y-t-y by omega,uy] at hf
        exact one_ne_zero hf
      have noX : x+y+Y-t-X ∉ B.light := by
        intro hu
        have hf := s.a1 _ hu
        rw [show X+(x+y+Y-t-X)-Y = x+y+Y-t-Y by omega,uY] at hf
        exact one_ne_zero hf
      have hv := s.expand _ (s.withUnit s.hy uy)
      rw [s.unif.swap.coeff _ nox,s.unif.swap.coeff _ noX,uy,uY] at hv
      refine bothEnds (d := B.weight t) (e := B.weight r) (g := B.weight n)
        (s.unif.fraction s.hx) (s.unif.swap.fraction s.hy).1 s.left s.right
        ?_ ?_ ?_ ?_ ?_ (B.indicator_cases (x+y+Y-t-x)) (B.indicator_cases (x+y+Y-t-X))
        (A.indicator_cases (x+y+Y-t-t)) (A.indicator_cases (x+y+Y-t-r))
        (A.indicator_cases (x+y+Y-t-n)) ?_
      · linarith only [h0]
      · linarith only [h4]
      · linarith only [h3]
      · linarith only [h2]
      · linarith only [h1]
      · linarith only [hv]
    · intro h
      have h0 : B.indicator (x+n-X) = 1 := h 26 (by decide)
      have h1 : B.indicator (x+t-X) = 1 := h 54 (by decide)
      have h2 : A.indicator (x+Y-n) = 1 := h 58 (by decide)
      have h3 : A.indicator (x+Y-t) = 1 := h 62 (by decide)
      exact units_separate s.unif (by omega) (by omega) h2 h0 h3 h1
    · intro h
      have h0 : B.indicator (x+n-X) = 1 := h 26 (by decide)
      have h1 : B.indicator (x+r-X) = 1 := h 40 (by decide)
      have h2 : A.indicator (x+t-n) = 1 := h 44 (by decide)
      have h3 : A.indicator (x+t-r) = 1 := h 46 (by decide)
      exact units_separate s.unif (by omega) (by omega) h2 h0 h3 h1
    · intro h
      have h0 : B.indicator (x+r-X) = 1 := h 40 (by decide)
      have h1 : B.indicator (x+t-X) = 1 := h 54 (by decide)
      have h2 : A.indicator (x+Y-r) = 1 := h 60 (by decide)
      have h3 : A.indicator (x+Y-t) = 1 := h 62 (by decide)
      exact units_separate s.unif (by omega) (by omega) h2 h0 h3 h1
    · intro h
      have h0 : A.indicator (x+r-t) = 1 := h 34 (by decide)
      have h1 : B.indicator (x+r-X) = 1 := h 40 (by decide)
      have h2 : A.indicator (X+n-t) = 1 := h 90 (by decide)
      exact mixed_separate s.unif s.hn (by omega) h2 h1 h0
    · intro h
      have h0 : A.indicator (x+t-r) = 1 := h 46 (by decide)
      have h1 : B.indicator (x+t-X) = 1 := h 54 (by decide)
      have h2 : A.indicator (X+n-r) = 1 := h 88 (by decide)
      exact mixed_separate s.unif s.hn (by omega) h2 h1 h0
    · intro h
      have h0 : A.indicator (x+Y-r) = 1 := h 60 (by decide)
      have h1 : A.indicator (X+n-r) = 1 := h 88 (by decide)
      have h2 : B.indicator (X+n-x) = 1 := h 94 (by decide)
      exact mixed_separate s.unif s.hY (by omega) h0 h2 h1
    · intro h
      have h0 : A.indicator (x+Y-t) = 1 := h 62 (by decide)
      have h1 : A.indicator (X+n-t) = 1 := h 90 (by decide)
      have h2 : B.indicator (X+n-x) = 1 := h 94 (by decide)
      exact mixed_separate s.unif s.hY (by omega) h0 h2 h1
  · exact pattern0 s e0 e1 e2 e3 e4 e5 e6 e7 e8
  · intro shift hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · intro hn
      have w0 : A.indicator (x+Y-n) = 1 := hn 58 (by decide)
      have u0 : A.indicator (x+Y-n+y-y) = 1 := by rw [show x+Y-n+y-y = x+Y-n by omega,w0]
      have w1 : A.indicator (x+y-n) = 1 := hn 2 (by decide)
      have u4 : A.indicator (x+Y-n+y-Y) = 1 := by rw [show x+Y-n+y-Y = x+y-n by omega,w1]
      have ex1 : x+Y-n+y ≠ x+n := by
        intro he
        have hz : A.indicator (x+Y-n+y-y) = 0 := by
          refine Eq.trans (congrArg A.indicator ?_) (s.a0 _ s.hn)
          omega
        exact zero_ne_one (hz.symm.trans u0)
      have ex2 : x+Y-n+y ≠ x+r := by
        intro he
        have hz : A.indicator (x+Y-n+y-y) = 0 := by
          refine Eq.trans (congrArg A.indicator ?_) (s.a0 _ s.hr)
          omega
        exact zero_ne_one (hz.symm.trans u0)
      have ex3 : x+Y-n+y ≠ x+t := by
        intro he
        have hz : A.indicator (x+Y-n+y-y) = 0 := by
          refine Eq.trans (congrArg A.indicator ?_) (s.a0 _ s.ht)
          omega
        exact zero_ne_one (hz.symm.trans u0)
      have ex6 : x+Y-n+y ≠ X+n := by
        intro he
        have hz : A.indicator (x+Y-n+y-Y) = 0 := by
          refine Eq.trans (congrArg A.indicator ?_) (s.a1 _ s.hn)
          omega
        exact zero_ne_one (hz.symm.trans u4)
      have ex7 : x+Y-n+y ≠ X+r := by
        intro he
        have hz : A.indicator (x+Y-n+y-Y) = 0 := by
          refine Eq.trans (congrArg A.indicator ?_) (s.a1 _ s.hr)
          omega
        exact zero_ne_one (hz.symm.trans u4)
      have ex8 : x+Y-n+y ≠ X+t := by
        intro he
        have hz : A.indicator (x+Y-n+y-Y) = 0 := by
          refine Eq.trans (congrArg A.indicator ?_) (s.a1 _ s.ht)
          omega
        exact zero_ne_one (hz.symm.trans u4)
      right
      have hv := s.expand _ (s.withUnit s.hy u0)
      rw [s.unif.swap.coeff (x+Y-n+y-x) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at hv
      rw [s.unif.swap.coeff (x+Y-n+y-X) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at hv
      rw [u0] at hv
      rw [u4] at hv
      rw [wl,wr] at hv
      refine finish (addFree (addFree (addFree (addFree (addFree ((s.data.rep_mt.add (s.data.rep_mb.add s.data.rep_mI.neg)).init (f := literal (flags A B x X y n r t Y))) s.data.rep_md (A.indicator_cases (x+Y-n+y-n))) s.data.rep_me (A.indicator_cases (x+Y-n+y-r))) s.data.rep_mg (A.indicator_cases (x+Y-n+y-t))) s.data.rep_ma (B.indicator_cases (x+Y-n+y-x))) s.data.rep_mc (B.indicator_cases (x+Y-n+y-X))) (by decide) ?_
      change B.indicator (x+Y-n+y-X) * A.weight X + (B.indicator (x+Y-n+y-x) * A.weight x + (A.indicator (x+Y-n+y-t) * B.weight t + (A.indicator (x+Y-n+y-r) * B.weight r + (A.indicator (x+Y-n+y-n) * B.weight n + ((1-A.weight X) + ((1-A.weight x) + (-1))))))) = 0
      linarith only [hv]
    · intro hn
      have w0 : A.indicator (x+Y-r) = 1 := hn 60 (by decide)
      have u0 : A.indicator (x+Y-r+y-y) = 1 := by rw [show x+Y-r+y-y = x+Y-r by omega,w0]
      have w1 : A.indicator (x+y-r) = 1 := hn 4 (by decide)
      have u4 : A.indicator (x+Y-r+y-Y) = 1 := by rw [show x+Y-r+y-Y = x+y-r by omega,w1]
      have ex1 : x+Y-r+y ≠ x+n := by
        intro he
        have hz : A.indicator (x+Y-r+y-y) = 0 := by
          refine Eq.trans (congrArg A.indicator ?_) (s.a0 _ s.hn)
          omega
        exact zero_ne_one (hz.symm.trans u0)
      have ex2 : x+Y-r+y ≠ x+r := by
        intro he
        have hz : A.indicator (x+Y-r+y-y) = 0 := by
          refine Eq.trans (congrArg A.indicator ?_) (s.a0 _ s.hr)
          omega
        exact zero_ne_one (hz.symm.trans u0)
      have ex3 : x+Y-r+y ≠ x+t := by
        intro he
        have hz : A.indicator (x+Y-r+y-y) = 0 := by
          refine Eq.trans (congrArg A.indicator ?_) (s.a0 _ s.ht)
          omega
        exact zero_ne_one (hz.symm.trans u0)
      have ex6 : x+Y-r+y ≠ X+n := by
        intro he
        have hz : A.indicator (x+Y-r+y-Y) = 0 := by
          refine Eq.trans (congrArg A.indicator ?_) (s.a1 _ s.hn)
          omega
        exact zero_ne_one (hz.symm.trans u4)
      have ex7 : x+Y-r+y ≠ X+r := by
        intro he
        have hz : A.indicator (x+Y-r+y-Y) = 0 := by
          refine Eq.trans (congrArg A.indicator ?_) (s.a1 _ s.hr)
          omega
        exact zero_ne_one (hz.symm.trans u4)
      have ex8 : x+Y-r+y ≠ X+t := by
        intro he
        have hz : A.indicator (x+Y-r+y-Y) = 0 := by
          refine Eq.trans (congrArg A.indicator ?_) (s.a1 _ s.ht)
          omega
        exact zero_ne_one (hz.symm.trans u4)
      right
      have hv := s.expand _ (s.withUnit s.hy u0)
      rw [s.unif.swap.coeff (x+Y-r+y-x) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at hv
      rw [s.unif.swap.coeff (x+Y-r+y-X) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at hv
      rw [u0] at hv
      rw [u4] at hv
      rw [wl,wr] at hv
      refine finish (addFree (addFree (addFree (addFree (addFree ((s.data.rep_mt.add (s.data.rep_mb.add s.data.rep_mI.neg)).init (f := literal (flags A B x X y n r t Y))) s.data.rep_md (A.indicator_cases (x+Y-r+y-n))) s.data.rep_me (A.indicator_cases (x+Y-r+y-r))) s.data.rep_mg (A.indicator_cases (x+Y-r+y-t))) s.data.rep_ma (B.indicator_cases (x+Y-r+y-x))) s.data.rep_mc (B.indicator_cases (x+Y-r+y-X))) (by decide) ?_
      change B.indicator (x+Y-r+y-X) * A.weight X + (B.indicator (x+Y-r+y-x) * A.weight x + (A.indicator (x+Y-r+y-t) * B.weight t + (A.indicator (x+Y-r+y-r) * B.weight r + (A.indicator (x+Y-r+y-n) * B.weight n + ((1-A.weight X) + ((1-A.weight x) + (-1))))))) = 0
      linarith only [hv]
    · intro hn
      have w0 : A.indicator (x+t-n) = 1 := hn 44 (by decide)
      have u2 : A.indicator (x+t-n+r-r) = 1 := by rw [show x+t-n+r-r = x+t-n by omega,w0]
      have w1 : A.indicator (x+r-n) = 1 := hn 30 (by decide)
      have u3 : A.indicator (x+t-n+r-t) = 1 := by rw [show x+t-n+r-t = x+r-n by omega,w1]
      by_cases ex0 : x+t-n+r = x+y
      · left
        refine ⟨[4, 6],by decide,?_⟩
        intro j hj
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
        rcases hj with rfl|rfl
        · change A.indicator (x+y-r) = 1
          rw [show x+y-r = x+t-n+r-r by omega,u2]
        · change A.indicator (x+y-t) = 1
          rw [show x+y-t = x+t-n+r-t by omega,u3]
      by_cases ex1 : x+t-n+r = x+n
      · left
        refine ⟨[18, 20],by decide,?_⟩
        intro j hj
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
        rcases hj with rfl|rfl
        · change A.indicator (x+n-r) = 1
          rw [show x+n-r = x+t-n+r-r by omega,u2]
        · change A.indicator (x+n-t) = 1
          rw [show x+n-t = x+t-n+r-t by omega,u3]
      by_cases ex4 : x+t-n+r = x+Y
      · left
        refine ⟨[60, 62],by decide,?_⟩
        intro j hj
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
        rcases hj with rfl|rfl
        · change A.indicator (x+Y-r) = 1
          rw [show x+Y-r = x+t-n+r-r by omega,u2]
        · change A.indicator (x+Y-t) = 1
          rw [show x+Y-t = x+t-n+r-t by omega,u3]
      by_cases ex5 : x+t-n+r = X+y
      · left
        refine ⟨[74, 76],by decide,?_⟩
        intro j hj
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
        rcases hj with rfl|rfl
        · change A.indicator (X+y-r) = 1
          rw [show X+y-r = x+t-n+r-r by omega,u2]
        · change A.indicator (X+y-t) = 1
          rw [show X+y-t = x+t-n+r-t by omega,u3]
      by_cases ex6 : x+t-n+r = X+n
      · left
        refine ⟨[88, 90],by decide,?_⟩
        intro j hj
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
        rcases hj with rfl|rfl
        · change A.indicator (X+n-r) = 1
          rw [show X+n-r = x+t-n+r-r by omega,u2]
        · change A.indicator (X+n-t) = 1
          rw [show X+n-t = x+t-n+r-t by omega,u3]
      by_cases ex9 : x+t-n+r = X+Y
      · left
        refine ⟨[130, 132],by decide,?_⟩
        intro j hj
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
        rcases hj with rfl|rfl
        · change A.indicator (X+Y-r) = 1
          rw [show X+Y-r = x+t-n+r-r by omega,u2]
        · change A.indicator (X+Y-t) = 1
          rw [show X+Y-t = x+t-n+r-t by omega,u3]
      right
      have hv := s.expand _ (s.withUnit s.hr u2)
      rw [s.unif.swap.coeff (x+t-n+r-x) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at hv
      rw [s.unif.swap.coeff (x+t-n+r-X) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at hv
      rw [u2] at hv
      rw [u3] at hv
      rw [wl,wr] at hv
      refine finish (addFree (addFree (addFree (addFree (addFree ((s.data.rep_mg.add (s.data.rep_me.add s.data.rep_mI.neg)).init (f := literal (flags A B x X y n r t Y))) s.data.rep_mb (A.indicator_cases (x+t-n+r-y))) s.data.rep_md (A.indicator_cases (x+t-n+r-n))) s.data.rep_mt (A.indicator_cases (x+t-n+r-Y))) s.data.rep_ma (B.indicator_cases (x+t-n+r-x))) s.data.rep_mc (B.indicator_cases (x+t-n+r-X))) (by decide) ?_
      change B.indicator (x+t-n+r-X) * A.weight X + (B.indicator (x+t-n+r-x) * A.weight x + (A.indicator (x+t-n+r-Y) * (1-A.weight X) + (A.indicator (x+t-n+r-n) * B.weight n + (A.indicator (x+t-n+r-y) * (1-A.weight x) + (B.weight t + (B.weight r + (-1))))))) = 0
      linarith only [hv]
    · intro hn
      have w0 : A.indicator (x+Y-n) = 1 := hn 58 (by decide)
      have u3 : A.indicator (x+Y-n+t-t) = 1 := by rw [show x+Y-n+t-t = x+Y-n by omega,w0]
      have w1 : A.indicator (x+t-n) = 1 := hn 44 (by decide)
      have u4 : A.indicator (x+Y-n+t-Y) = 1 := by rw [show x+Y-n+t-Y = x+t-n by omega,w1]
      by_cases ex1 : x+Y-n+t = x+n
      · left
        refine ⟨[20, 22],by decide,?_⟩
        intro j hj
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
        rcases hj with rfl|rfl
        · change A.indicator (x+n-t) = 1
          rw [show x+n-t = x+Y-n+t-t by omega,u3]
        · change A.indicator (x+n-Y) = 1
          rw [show x+n-Y = x+Y-n+t-Y by omega,u4]
      by_cases ex2 : x+Y-n+t = x+r
      · left
        refine ⟨[34, 36],by decide,?_⟩
        intro j hj
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
        rcases hj with rfl|rfl
        · change A.indicator (x+r-t) = 1
          rw [show x+r-t = x+Y-n+t-t by omega,u3]
        · change A.indicator (x+r-Y) = 1
          rw [show x+r-Y = x+Y-n+t-Y by omega,u4]
      have ex5 : x+Y-n+t ≠ X+y := by
        intro he
        have hz : A.indicator (x+Y-n+t-Y) = 0 := by
          refine Eq.trans (congrArg A.indicator ?_) (s.a1 _ s.hy)
          omega
        exact zero_ne_one (hz.symm.trans u4)
      have ex6 : x+Y-n+t ≠ X+n := by
        intro he
        have hz : A.indicator (x+Y-n+t-Y) = 0 := by
          refine Eq.trans (congrArg A.indicator ?_) (s.a1 _ s.hn)
          omega
        exact zero_ne_one (hz.symm.trans u4)
      have ex7 : x+Y-n+t ≠ X+r := by
        intro he
        have hz : A.indicator (x+Y-n+t-Y) = 0 := by
          refine Eq.trans (congrArg A.indicator ?_) (s.a1 _ s.hr)
          omega
        exact zero_ne_one (hz.symm.trans u4)
      right
      have hv := s.expand _ (s.withUnit s.ht u3)
      rw [s.unif.swap.coeff (x+Y-n+t-x) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at hv
      rw [s.unif.swap.coeff (x+Y-n+t-X) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at hv
      rw [u3] at hv
      rw [u4] at hv
      rw [wl,wr] at hv
      refine finish (addFree (addFree (addFree (addFree (addFree ((s.data.rep_mt.add (s.data.rep_mg.add s.data.rep_mI.neg)).init (f := literal (flags A B x X y n r t Y))) s.data.rep_mb (A.indicator_cases (x+Y-n+t-y))) s.data.rep_md (A.indicator_cases (x+Y-n+t-n))) s.data.rep_me (A.indicator_cases (x+Y-n+t-r))) s.data.rep_ma (B.indicator_cases (x+Y-n+t-x))) s.data.rep_mc (B.indicator_cases (x+Y-n+t-X))) (by decide) ?_
      change B.indicator (x+Y-n+t-X) * A.weight X + (B.indicator (x+Y-n+t-x) * A.weight x + (A.indicator (x+Y-n+t-r) * B.weight r + (A.indicator (x+Y-n+t-n) * B.weight n + (A.indicator (x+Y-n+t-y) * (1-A.weight x) + ((1-A.weight X) + (B.weight t + (-1))))))) = 0
      linarith only [hv]
    · intro hn
      have w0 : A.indicator (x+r-t) = 1 := hn 34 (by decide)
      have u0 : A.indicator (x+r-t+y-y) = 1 := by rw [show x+r-t+y-y = x+r-t by omega,w0]
      have w1 : A.indicator (x+y-t) = 1 := hn 6 (by decide)
      have u2 : A.indicator (x+r-t+y-r) = 1 := by rw [show x+r-t+y-r = x+y-t by omega,w1]
      have ex1 : x+r-t+y ≠ x+n := by
        intro he
        have hz : A.indicator (x+r-t+y-y) = 0 := by
          refine Eq.trans (congrArg A.indicator ?_) (s.a0 _ s.hn)
          omega
        exact zero_ne_one (hz.symm.trans u0)
      have ex3 : x+r-t+y ≠ x+t := by
        intro he
        have hz : A.indicator (x+r-t+y-y) = 0 := by
          refine Eq.trans (congrArg A.indicator ?_) (s.a0 _ s.ht)
          omega
        exact zero_ne_one (hz.symm.trans u0)
      by_cases ex6 : x+r-t+y = X+n
      · left
        refine ⟨[84, 88],by decide,?_⟩
        intro j hj
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
        rcases hj with rfl|rfl
        · change A.indicator (X+n-y) = 1
          rw [show X+n-y = x+r-t+y-y by omega,u0]
        · change A.indicator (X+n-r) = 1
          rw [show X+n-r = x+r-t+y-r by omega,u2]
      by_cases ex8 : x+r-t+y = X+t
      · left
        refine ⟨[112, 116],by decide,?_⟩
        intro j hj
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
        rcases hj with rfl|rfl
        · change A.indicator (X+t-y) = 1
          rw [show X+t-y = x+r-t+y-y by omega,u0]
        · change A.indicator (X+t-r) = 1
          rw [show X+t-r = x+r-t+y-r by omega,u2]
      right
      have hv := s.expand _ (s.withUnit s.hy u0)
      rw [s.unif.swap.coeff (x+r-t+y-x) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at hv
      rw [s.unif.swap.coeff (x+r-t+y-X) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at hv
      rw [u0] at hv
      rw [u2] at hv
      rw [wl,wr] at hv
      refine finish (addFree (addFree (addFree (addFree (addFree ((s.data.rep_me.add (s.data.rep_mb.add s.data.rep_mI.neg)).init (f := literal (flags A B x X y n r t Y))) s.data.rep_md (A.indicator_cases (x+r-t+y-n))) s.data.rep_mg (A.indicator_cases (x+r-t+y-t))) s.data.rep_mt (A.indicator_cases (x+r-t+y-Y))) s.data.rep_ma (B.indicator_cases (x+r-t+y-x))) s.data.rep_mc (B.indicator_cases (x+r-t+y-X))) (by decide) ?_
      change B.indicator (x+r-t+y-X) * A.weight X + (B.indicator (x+r-t+y-x) * A.weight x + (A.indicator (x+r-t+y-Y) * (1-A.weight X) + (A.indicator (x+r-t+y-t) * B.weight t + (A.indicator (x+r-t+y-n) * B.weight n + (B.weight r + ((1-A.weight x) + (-1))))))) = 0
      linarith only [hv]
    · intro hn
      have w0 : A.indicator (x+Y-r) = 1 := hn 60 (by decide)
      have u3 : A.indicator (x+Y-r+t-t) = 1 := by rw [show x+Y-r+t-t = x+Y-r by omega,w0]
      have w1 : A.indicator (x+t-r) = 1 := hn 46 (by decide)
      have u4 : A.indicator (x+Y-r+t-Y) = 1 := by rw [show x+Y-r+t-Y = x+t-r by omega,w1]
      by_cases ex1 : x+Y-r+t = x+n
      · left
        refine ⟨[20, 22],by decide,?_⟩
        intro j hj
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
        rcases hj with rfl|rfl
        · change A.indicator (x+n-t) = 1
          rw [show x+n-t = x+Y-r+t-t by omega,u3]
        · change A.indicator (x+n-Y) = 1
          rw [show x+n-Y = x+Y-r+t-Y by omega,u4]
      by_cases ex2 : x+Y-r+t = x+r
      · left
        refine ⟨[34, 36],by decide,?_⟩
        intro j hj
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
        rcases hj with rfl|rfl
        · change A.indicator (x+r-t) = 1
          rw [show x+r-t = x+Y-r+t-t by omega,u3]
        · change A.indicator (x+r-Y) = 1
          rw [show x+r-Y = x+Y-r+t-Y by omega,u4]
      have ex5 : x+Y-r+t ≠ X+y := by
        intro he
        have hz : A.indicator (x+Y-r+t-Y) = 0 := by
          refine Eq.trans (congrArg A.indicator ?_) (s.a1 _ s.hy)
          omega
        exact zero_ne_one (hz.symm.trans u4)
      have ex6 : x+Y-r+t ≠ X+n := by
        intro he
        have hz : A.indicator (x+Y-r+t-Y) = 0 := by
          refine Eq.trans (congrArg A.indicator ?_) (s.a1 _ s.hn)
          omega
        exact zero_ne_one (hz.symm.trans u4)
      have ex7 : x+Y-r+t ≠ X+r := by
        intro he
        have hz : A.indicator (x+Y-r+t-Y) = 0 := by
          refine Eq.trans (congrArg A.indicator ?_) (s.a1 _ s.hr)
          omega
        exact zero_ne_one (hz.symm.trans u4)
      right
      have hv := s.expand _ (s.withUnit s.ht u3)
      rw [s.unif.swap.coeff (x+Y-r+t-x) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at hv
      rw [s.unif.swap.coeff (x+Y-r+t-X) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at hv
      rw [u3] at hv
      rw [u4] at hv
      rw [wl,wr] at hv
      refine finish (addFree (addFree (addFree (addFree (addFree ((s.data.rep_mt.add (s.data.rep_mg.add s.data.rep_mI.neg)).init (f := literal (flags A B x X y n r t Y))) s.data.rep_mb (A.indicator_cases (x+Y-r+t-y))) s.data.rep_md (A.indicator_cases (x+Y-r+t-n))) s.data.rep_me (A.indicator_cases (x+Y-r+t-r))) s.data.rep_ma (B.indicator_cases (x+Y-r+t-x))) s.data.rep_mc (B.indicator_cases (x+Y-r+t-X))) (by decide) ?_
      change B.indicator (x+Y-r+t-X) * A.weight X + (B.indicator (x+Y-r+t-x) * A.weight x + (A.indicator (x+Y-r+t-r) * B.weight r + (A.indicator (x+Y-r+t-n) * B.weight n + (A.indicator (x+Y-r+t-y) * (1-A.weight x) + ((1-A.weight X) + (B.weight t + (-1))))))) = 0
      linarith only [hv]
    · intro hn
      have w0 : A.indicator (x+n-t) = 1 := hn 20 (by decide)
      have u0 : A.indicator (x+n-t+y-y) = 1 := by rw [show x+n-t+y-y = x+n-t by omega,w0]
      have w1 : A.indicator (x+y-t) = 1 := hn 6 (by decide)
      have u1 : A.indicator (x+n-t+y-n) = 1 := by rw [show x+n-t+y-n = x+y-t by omega,w1]
      have ex2 : x+n-t+y ≠ x+r := by
        intro he
        have hz : A.indicator (x+n-t+y-y) = 0 := by
          refine Eq.trans (congrArg A.indicator ?_) (s.a0 _ s.hr)
          omega
        exact zero_ne_one (hz.symm.trans u0)
      have ex3 : x+n-t+y ≠ x+t := by
        intro he
        have hz : A.indicator (x+n-t+y-y) = 0 := by
          refine Eq.trans (congrArg A.indicator ?_) (s.a0 _ s.ht)
          omega
        exact zero_ne_one (hz.symm.trans u0)
      by_cases ex7 : x+n-t+y = X+r
      · left
        refine ⟨[98, 100],by decide,?_⟩
        intro j hj
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
        rcases hj with rfl|rfl
        · change A.indicator (X+r-y) = 1
          rw [show X+r-y = x+n-t+y-y by omega,u0]
        · change A.indicator (X+r-n) = 1
          rw [show X+r-n = x+n-t+y-n by omega,u1]
      by_cases ex8 : x+n-t+y = X+t
      · left
        refine ⟨[112, 114],by decide,?_⟩
        intro j hj
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
        rcases hj with rfl|rfl
        · change A.indicator (X+t-y) = 1
          rw [show X+t-y = x+n-t+y-y by omega,u0]
        · change A.indicator (X+t-n) = 1
          rw [show X+t-n = x+n-t+y-n by omega,u1]
      right
      have hv := s.expand _ (s.withUnit s.hy u0)
      rw [s.unif.swap.coeff (x+n-t+y-x) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at hv
      rw [s.unif.swap.coeff (x+n-t+y-X) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at hv
      rw [u0] at hv
      rw [u1] at hv
      rw [wl,wr] at hv
      refine finish (addFree (addFree (addFree (addFree (addFree ((s.data.rep_md.add (s.data.rep_mb.add s.data.rep_mI.neg)).init (f := literal (flags A B x X y n r t Y))) s.data.rep_me (A.indicator_cases (x+n-t+y-r))) s.data.rep_mg (A.indicator_cases (x+n-t+y-t))) s.data.rep_mt (A.indicator_cases (x+n-t+y-Y))) s.data.rep_ma (B.indicator_cases (x+n-t+y-x))) s.data.rep_mc (B.indicator_cases (x+n-t+y-X))) (by decide) ?_
      change B.indicator (x+n-t+y-X) * A.weight X + (B.indicator (x+n-t+y-x) * A.weight x + (A.indicator (x+n-t+y-Y) * (1-A.weight X) + (A.indicator (x+n-t+y-t) * B.weight t + (A.indicator (x+n-t+y-r) * B.weight r + (B.weight n + ((1-A.weight x) + (-1))))))) = 0
      linarith only [hv]
    · intro hn
      have w0 : A.indicator (x+Y-t) = 1 := hn 62 (by decide)
      have u0 : A.indicator (x+Y-t+y-y) = 1 := by rw [show x+Y-t+y-y = x+Y-t by omega,w0]
      have w1 : A.indicator (x+y-t) = 1 := hn 6 (by decide)
      have u4 : A.indicator (x+Y-t+y-Y) = 1 := by rw [show x+Y-t+y-Y = x+y-t by omega,w1]
      have ex1 : x+Y-t+y ≠ x+n := by
        intro he
        have hz : A.indicator (x+Y-t+y-y) = 0 := by
          refine Eq.trans (congrArg A.indicator ?_) (s.a0 _ s.hn)
          omega
        exact zero_ne_one (hz.symm.trans u0)
      have ex2 : x+Y-t+y ≠ x+r := by
        intro he
        have hz : A.indicator (x+Y-t+y-y) = 0 := by
          refine Eq.trans (congrArg A.indicator ?_) (s.a0 _ s.hr)
          omega
        exact zero_ne_one (hz.symm.trans u0)
      have ex3 : x+Y-t+y ≠ x+t := by
        intro he
        have hz : A.indicator (x+Y-t+y-y) = 0 := by
          refine Eq.trans (congrArg A.indicator ?_) (s.a0 _ s.ht)
          omega
        exact zero_ne_one (hz.symm.trans u0)
      have ex6 : x+Y-t+y ≠ X+n := by
        intro he
        have hz : A.indicator (x+Y-t+y-Y) = 0 := by
          refine Eq.trans (congrArg A.indicator ?_) (s.a1 _ s.hn)
          omega
        exact zero_ne_one (hz.symm.trans u4)
      have ex7 : x+Y-t+y ≠ X+r := by
        intro he
        have hz : A.indicator (x+Y-t+y-Y) = 0 := by
          refine Eq.trans (congrArg A.indicator ?_) (s.a1 _ s.hr)
          omega
        exact zero_ne_one (hz.symm.trans u4)
      have ex8 : x+Y-t+y ≠ X+t := by
        intro he
        have hz : A.indicator (x+Y-t+y-Y) = 0 := by
          refine Eq.trans (congrArg A.indicator ?_) (s.a1 _ s.ht)
          omega
        exact zero_ne_one (hz.symm.trans u4)
      right
      have hv := s.expand _ (s.withUnit s.hy u0)
      rw [s.unif.swap.coeff (x+Y-t+y-x) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at hv
      rw [s.unif.swap.coeff (x+Y-t+y-X) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at hv
      rw [u0] at hv
      rw [u4] at hv
      rw [wl,wr] at hv
      refine finish (addFree (addFree (addFree (addFree (addFree ((s.data.rep_mt.add (s.data.rep_mb.add s.data.rep_mI.neg)).init (f := literal (flags A B x X y n r t Y))) s.data.rep_md (A.indicator_cases (x+Y-t+y-n))) s.data.rep_me (A.indicator_cases (x+Y-t+y-r))) s.data.rep_mg (A.indicator_cases (x+Y-t+y-t))) s.data.rep_ma (B.indicator_cases (x+Y-t+y-x))) s.data.rep_mc (B.indicator_cases (x+Y-t+y-X))) (by decide) ?_
      change B.indicator (x+Y-t+y-X) * A.weight X + (B.indicator (x+Y-t+y-x) * A.weight x + (A.indicator (x+Y-t+y-t) * B.weight t + (A.indicator (x+Y-t+y-r) * B.weight r + (A.indicator (x+Y-t+y-n) * B.weight n + ((1-A.weight X) + ((1-A.weight x) + (-1))))))) = 0
      linarith only [hv]
    · intro hn
      have w0 : A.indicator (x+t-r) = 1 := hn 46 (by decide)
      have u0 : A.indicator (x+t-r+y-y) = 1 := by rw [show x+t-r+y-y = x+t-r by omega,w0]
      have w1 : A.indicator (x+y-r) = 1 := hn 4 (by decide)
      have u3 : A.indicator (x+t-r+y-t) = 1 := by rw [show x+t-r+y-t = x+y-r by omega,w1]
      have ex1 : x+t-r+y ≠ x+n := by
        intro he
        have hz : A.indicator (x+t-r+y-y) = 0 := by
          refine Eq.trans (congrArg A.indicator ?_) (s.a0 _ s.hn)
          omega
        exact zero_ne_one (hz.symm.trans u0)
      have ex2 : x+t-r+y ≠ x+r := by
        intro he
        have hz : A.indicator (x+t-r+y-y) = 0 := by
          refine Eq.trans (congrArg A.indicator ?_) (s.a0 _ s.hr)
          omega
        exact zero_ne_one (hz.symm.trans u0)
      by_cases ex6 : x+t-r+y = X+n
      · left
        refine ⟨[84, 90],by decide,?_⟩
        intro j hj
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
        rcases hj with rfl|rfl
        · change A.indicator (X+n-y) = 1
          rw [show X+n-y = x+t-r+y-y by omega,u0]
        · change A.indicator (X+n-t) = 1
          rw [show X+n-t = x+t-r+y-t by omega,u3]
      by_cases ex7 : x+t-r+y = X+r
      · left
        refine ⟨[98, 104],by decide,?_⟩
        intro j hj
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
        rcases hj with rfl|rfl
        · change A.indicator (X+r-y) = 1
          rw [show X+r-y = x+t-r+y-y by omega,u0]
        · change A.indicator (X+r-t) = 1
          rw [show X+r-t = x+t-r+y-t by omega,u3]
      right
      have hv := s.expand _ (s.withUnit s.hy u0)
      rw [s.unif.swap.coeff (x+t-r+y-x) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at hv
      rw [s.unif.swap.coeff (x+t-r+y-X) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at hv
      rw [u0] at hv
      rw [u3] at hv
      rw [wl,wr] at hv
      refine finish (addFree (addFree (addFree (addFree (addFree ((s.data.rep_mg.add (s.data.rep_mb.add s.data.rep_mI.neg)).init (f := literal (flags A B x X y n r t Y))) s.data.rep_md (A.indicator_cases (x+t-r+y-n))) s.data.rep_me (A.indicator_cases (x+t-r+y-r))) s.data.rep_mt (A.indicator_cases (x+t-r+y-Y))) s.data.rep_ma (B.indicator_cases (x+t-r+y-x))) s.data.rep_mc (B.indicator_cases (x+t-r+y-X))) (by decide) ?_
      change B.indicator (x+t-r+y-X) * A.weight X + (B.indicator (x+t-r+y-x) * A.weight x + (A.indicator (x+t-r+y-Y) * (1-A.weight X) + (A.indicator (x+t-r+y-r) * B.weight r + (A.indicator (x+t-r+y-n) * B.weight n + (B.weight t + ((1-A.weight x) + (-1))))))) = 0
      linarith only [hv]
    · intro hn
      have w0 : A.indicator (x+n-r) = 1 := hn 18 (by decide)
      have u0 : A.indicator (x+n-r+y-y) = 1 := by rw [show x+n-r+y-y = x+n-r by omega,w0]
      have w1 : A.indicator (x+y-r) = 1 := hn 4 (by decide)
      have u1 : A.indicator (x+n-r+y-n) = 1 := by rw [show x+n-r+y-n = x+y-r by omega,w1]
      have ex2 : x+n-r+y ≠ x+r := by
        intro he
        have hz : A.indicator (x+n-r+y-y) = 0 := by
          refine Eq.trans (congrArg A.indicator ?_) (s.a0 _ s.hr)
          omega
        exact zero_ne_one (hz.symm.trans u0)
      have ex3 : x+n-r+y ≠ x+t := by
        intro he
        have hz : A.indicator (x+n-r+y-y) = 0 := by
          refine Eq.trans (congrArg A.indicator ?_) (s.a0 _ s.ht)
          omega
        exact zero_ne_one (hz.symm.trans u0)
      by_cases ex7 : x+n-r+y = X+r
      · left
        refine ⟨[98, 100],by decide,?_⟩
        intro j hj
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
        rcases hj with rfl|rfl
        · change A.indicator (X+r-y) = 1
          rw [show X+r-y = x+n-r+y-y by omega,u0]
        · change A.indicator (X+r-n) = 1
          rw [show X+r-n = x+n-r+y-n by omega,u1]
      by_cases ex8 : x+n-r+y = X+t
      · left
        refine ⟨[112, 114],by decide,?_⟩
        intro j hj
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
        rcases hj with rfl|rfl
        · change A.indicator (X+t-y) = 1
          rw [show X+t-y = x+n-r+y-y by omega,u0]
        · change A.indicator (X+t-n) = 1
          rw [show X+t-n = x+n-r+y-n by omega,u1]
      right
      have hv := s.expand _ (s.withUnit s.hy u0)
      rw [s.unif.swap.coeff (x+n-r+y-x) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at hv
      rw [s.unif.swap.coeff (x+n-r+y-X) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at hv
      rw [u0] at hv
      rw [u1] at hv
      rw [wl,wr] at hv
      refine finish (addFree (addFree (addFree (addFree (addFree ((s.data.rep_md.add (s.data.rep_mb.add s.data.rep_mI.neg)).init (f := literal (flags A B x X y n r t Y))) s.data.rep_me (A.indicator_cases (x+n-r+y-r))) s.data.rep_mg (A.indicator_cases (x+n-r+y-t))) s.data.rep_mt (A.indicator_cases (x+n-r+y-Y))) s.data.rep_ma (B.indicator_cases (x+n-r+y-x))) s.data.rep_mc (B.indicator_cases (x+n-r+y-X))) (by decide) ?_
      change B.indicator (x+n-r+y-X) * A.weight X + (B.indicator (x+n-r+y-x) * A.weight x + (A.indicator (x+n-r+y-Y) * (1-A.weight X) + (A.indicator (x+n-r+y-t) * B.weight t + (A.indicator (x+n-r+y-r) * B.weight r + (B.weight n + ((1-A.weight x) + (-1))))))) = 0
      linarith only [hv]
    · intro hn
      have w0 : A.indicator (x+Y-t) = 1 := hn 62 (by decide)
      have u2 : A.indicator (x+Y-t+r-r) = 1 := by rw [show x+Y-t+r-r = x+Y-t by omega,w0]
      have w1 : A.indicator (x+r-t) = 1 := hn 34 (by decide)
      have u4 : A.indicator (x+Y-t+r-Y) = 1 := by rw [show x+Y-t+r-Y = x+r-t by omega,w1]
      by_cases ex1 : x+Y-t+r = x+n
      · left
        refine ⟨[18, 22],by decide,?_⟩
        intro j hj
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
        rcases hj with rfl|rfl
        · change A.indicator (x+n-r) = 1
          rw [show x+n-r = x+Y-t+r-r by omega,u2]
        · change A.indicator (x+n-Y) = 1
          rw [show x+n-Y = x+Y-t+r-Y by omega,u4]
      by_cases ex3 : x+Y-t+r = x+t
      · left
        refine ⟨[46, 50],by decide,?_⟩
        intro j hj
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
        rcases hj with rfl|rfl
        · change A.indicator (x+t-r) = 1
          rw [show x+t-r = x+Y-t+r-r by omega,u2]
        · change A.indicator (x+t-Y) = 1
          rw [show x+t-Y = x+Y-t+r-Y by omega,u4]
      have ex5 : x+Y-t+r ≠ X+y := by
        intro he
        have hz : A.indicator (x+Y-t+r-Y) = 0 := by
          refine Eq.trans (congrArg A.indicator ?_) (s.a1 _ s.hy)
          omega
        exact zero_ne_one (hz.symm.trans u4)
      have ex6 : x+Y-t+r ≠ X+n := by
        intro he
        have hz : A.indicator (x+Y-t+r-Y) = 0 := by
          refine Eq.trans (congrArg A.indicator ?_) (s.a1 _ s.hn)
          omega
        exact zero_ne_one (hz.symm.trans u4)
      have ex8 : x+Y-t+r ≠ X+t := by
        intro he
        have hz : A.indicator (x+Y-t+r-Y) = 0 := by
          refine Eq.trans (congrArg A.indicator ?_) (s.a1 _ s.ht)
          omega
        exact zero_ne_one (hz.symm.trans u4)
      right
      have hv := s.expand _ (s.withUnit s.hr u2)
      rw [s.unif.swap.coeff (x+Y-t+r-x) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at hv
      rw [s.unif.swap.coeff (x+Y-t+r-X) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at hv
      rw [u2] at hv
      rw [u4] at hv
      rw [wl,wr] at hv
      refine finish (addFree (addFree (addFree (addFree (addFree ((s.data.rep_mt.add (s.data.rep_me.add s.data.rep_mI.neg)).init (f := literal (flags A B x X y n r t Y))) s.data.rep_mb (A.indicator_cases (x+Y-t+r-y))) s.data.rep_md (A.indicator_cases (x+Y-t+r-n))) s.data.rep_mg (A.indicator_cases (x+Y-t+r-t))) s.data.rep_ma (B.indicator_cases (x+Y-t+r-x))) s.data.rep_mc (B.indicator_cases (x+Y-t+r-X))) (by decide) ?_
      change B.indicator (x+Y-t+r-X) * A.weight X + (B.indicator (x+Y-t+r-x) * A.weight x + (A.indicator (x+Y-t+r-t) * B.weight t + (A.indicator (x+Y-t+r-n) * B.weight n + (A.indicator (x+Y-t+r-y) * (1-A.weight x) + ((1-A.weight X) + (B.weight r + (-1))))))) = 0
      linarith only [hv]
    · intro hn
      have w0 : A.indicator (x+Y-n) = 1 := hn 58 (by decide)
      have u2 : A.indicator (x+Y-n+r-r) = 1 := by rw [show x+Y-n+r-r = x+Y-n by omega,w0]
      have w1 : A.indicator (x+r-n) = 1 := hn 30 (by decide)
      have u4 : A.indicator (x+Y-n+r-Y) = 1 := by rw [show x+Y-n+r-Y = x+r-n by omega,w1]
      by_cases ex1 : x+Y-n+r = x+n
      · left
        refine ⟨[18, 22],by decide,?_⟩
        intro j hj
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
        rcases hj with rfl|rfl
        · change A.indicator (x+n-r) = 1
          rw [show x+n-r = x+Y-n+r-r by omega,u2]
        · change A.indicator (x+n-Y) = 1
          rw [show x+n-Y = x+Y-n+r-Y by omega,u4]
      by_cases ex3 : x+Y-n+r = x+t
      · left
        refine ⟨[46, 50],by decide,?_⟩
        intro j hj
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
        rcases hj with rfl|rfl
        · change A.indicator (x+t-r) = 1
          rw [show x+t-r = x+Y-n+r-r by omega,u2]
        · change A.indicator (x+t-Y) = 1
          rw [show x+t-Y = x+Y-n+r-Y by omega,u4]
      have ex5 : x+Y-n+r ≠ X+y := by
        intro he
        have hz : A.indicator (x+Y-n+r-Y) = 0 := by
          refine Eq.trans (congrArg A.indicator ?_) (s.a1 _ s.hy)
          omega
        exact zero_ne_one (hz.symm.trans u4)
      have ex6 : x+Y-n+r ≠ X+n := by
        intro he
        have hz : A.indicator (x+Y-n+r-Y) = 0 := by
          refine Eq.trans (congrArg A.indicator ?_) (s.a1 _ s.hn)
          omega
        exact zero_ne_one (hz.symm.trans u4)
      have ex8 : x+Y-n+r ≠ X+t := by
        intro he
        have hz : A.indicator (x+Y-n+r-Y) = 0 := by
          refine Eq.trans (congrArg A.indicator ?_) (s.a1 _ s.ht)
          omega
        exact zero_ne_one (hz.symm.trans u4)
      right
      have hv := s.expand _ (s.withUnit s.hr u2)
      rw [s.unif.swap.coeff (x+Y-n+r-x) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at hv
      rw [s.unif.swap.coeff (x+Y-n+r-X) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at hv
      rw [u2] at hv
      rw [u4] at hv
      rw [wl,wr] at hv
      refine finish (addFree (addFree (addFree (addFree (addFree ((s.data.rep_mt.add (s.data.rep_me.add s.data.rep_mI.neg)).init (f := literal (flags A B x X y n r t Y))) s.data.rep_mb (A.indicator_cases (x+Y-n+r-y))) s.data.rep_md (A.indicator_cases (x+Y-n+r-n))) s.data.rep_mg (A.indicator_cases (x+Y-n+r-t))) s.data.rep_ma (B.indicator_cases (x+Y-n+r-x))) s.data.rep_mc (B.indicator_cases (x+Y-n+r-X))) (by decide) ?_
      change B.indicator (x+Y-n+r-X) * A.weight X + (B.indicator (x+Y-n+r-x) * A.weight x + (A.indicator (x+Y-n+r-t) * B.weight t + (A.indicator (x+Y-n+r-n) * B.weight n + (A.indicator (x+Y-n+r-y) * (1-A.weight x) + ((1-A.weight X) + (B.weight r + (-1))))))) = 0
      linarith only [hv]
    · intro hn
      have w0 : A.indicator (x+t-n) = 1 := hn 44 (by decide)
      have u0 : A.indicator (x+t-n+y-y) = 1 := by rw [show x+t-n+y-y = x+t-n by omega,w0]
      have w1 : A.indicator (x+y-n) = 1 := hn 2 (by decide)
      have u3 : A.indicator (x+t-n+y-t) = 1 := by rw [show x+t-n+y-t = x+y-n by omega,w1]
      have ex1 : x+t-n+y ≠ x+n := by
        intro he
        have hz : A.indicator (x+t-n+y-y) = 0 := by
          refine Eq.trans (congrArg A.indicator ?_) (s.a0 _ s.hn)
          omega
        exact zero_ne_one (hz.symm.trans u0)
      have ex2 : x+t-n+y ≠ x+r := by
        intro he
        have hz : A.indicator (x+t-n+y-y) = 0 := by
          refine Eq.trans (congrArg A.indicator ?_) (s.a0 _ s.hr)
          omega
        exact zero_ne_one (hz.symm.trans u0)
      by_cases ex6 : x+t-n+y = X+n
      · left
        refine ⟨[84, 90],by decide,?_⟩
        intro j hj
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
        rcases hj with rfl|rfl
        · change A.indicator (X+n-y) = 1
          rw [show X+n-y = x+t-n+y-y by omega,u0]
        · change A.indicator (X+n-t) = 1
          rw [show X+n-t = x+t-n+y-t by omega,u3]
      by_cases ex7 : x+t-n+y = X+r
      · left
        refine ⟨[98, 104],by decide,?_⟩
        intro j hj
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
        rcases hj with rfl|rfl
        · change A.indicator (X+r-y) = 1
          rw [show X+r-y = x+t-n+y-y by omega,u0]
        · change A.indicator (X+r-t) = 1
          rw [show X+r-t = x+t-n+y-t by omega,u3]
      right
      have hv := s.expand _ (s.withUnit s.hy u0)
      rw [s.unif.swap.coeff (x+t-n+y-x) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at hv
      rw [s.unif.swap.coeff (x+t-n+y-X) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at hv
      rw [u0] at hv
      rw [u3] at hv
      rw [wl,wr] at hv
      refine finish (addFree (addFree (addFree (addFree (addFree ((s.data.rep_mg.add (s.data.rep_mb.add s.data.rep_mI.neg)).init (f := literal (flags A B x X y n r t Y))) s.data.rep_md (A.indicator_cases (x+t-n+y-n))) s.data.rep_me (A.indicator_cases (x+t-n+y-r))) s.data.rep_mt (A.indicator_cases (x+t-n+y-Y))) s.data.rep_ma (B.indicator_cases (x+t-n+y-x))) s.data.rep_mc (B.indicator_cases (x+t-n+y-X))) (by decide) ?_
      change B.indicator (x+t-n+y-X) * A.weight X + (B.indicator (x+t-n+y-x) * A.weight x + (A.indicator (x+t-n+y-Y) * (1-A.weight X) + (A.indicator (x+t-n+y-r) * B.weight r + (A.indicator (x+t-n+y-n) * B.weight n + (B.weight t + ((1-A.weight x) + (-1))))))) = 0
      linarith only [hv]
    · intro hn
      have w0 : A.indicator (x+r-n) = 1 := hn 30 (by decide)
      have u0 : A.indicator (x+r-n+y-y) = 1 := by rw [show x+r-n+y-y = x+r-n by omega,w0]
      have w1 : A.indicator (x+y-n) = 1 := hn 2 (by decide)
      have u2 : A.indicator (x+r-n+y-r) = 1 := by rw [show x+r-n+y-r = x+y-n by omega,w1]
      have ex1 : x+r-n+y ≠ x+n := by
        intro he
        have hz : A.indicator (x+r-n+y-y) = 0 := by
          refine Eq.trans (congrArg A.indicator ?_) (s.a0 _ s.hn)
          omega
        exact zero_ne_one (hz.symm.trans u0)
      have ex3 : x+r-n+y ≠ x+t := by
        intro he
        have hz : A.indicator (x+r-n+y-y) = 0 := by
          refine Eq.trans (congrArg A.indicator ?_) (s.a0 _ s.ht)
          omega
        exact zero_ne_one (hz.symm.trans u0)
      by_cases ex6 : x+r-n+y = X+n
      · left
        refine ⟨[84, 88],by decide,?_⟩
        intro j hj
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
        rcases hj with rfl|rfl
        · change A.indicator (X+n-y) = 1
          rw [show X+n-y = x+r-n+y-y by omega,u0]
        · change A.indicator (X+n-r) = 1
          rw [show X+n-r = x+r-n+y-r by omega,u2]
      by_cases ex8 : x+r-n+y = X+t
      · left
        refine ⟨[112, 116],by decide,?_⟩
        intro j hj
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
        rcases hj with rfl|rfl
        · change A.indicator (X+t-y) = 1
          rw [show X+t-y = x+r-n+y-y by omega,u0]
        · change A.indicator (X+t-r) = 1
          rw [show X+t-r = x+r-n+y-r by omega,u2]
      right
      have hv := s.expand _ (s.withUnit s.hy u0)
      rw [s.unif.swap.coeff (x+r-n+y-x) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at hv
      rw [s.unif.swap.coeff (x+r-n+y-X) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at hv
      rw [u0] at hv
      rw [u2] at hv
      rw [wl,wr] at hv
      refine finish (addFree (addFree (addFree (addFree (addFree ((s.data.rep_me.add (s.data.rep_mb.add s.data.rep_mI.neg)).init (f := literal (flags A B x X y n r t Y))) s.data.rep_md (A.indicator_cases (x+r-n+y-n))) s.data.rep_mg (A.indicator_cases (x+r-n+y-t))) s.data.rep_mt (A.indicator_cases (x+r-n+y-Y))) s.data.rep_ma (B.indicator_cases (x+r-n+y-x))) s.data.rep_mc (B.indicator_cases (x+r-n+y-X))) (by decide) ?_
      change B.indicator (x+r-n+y-X) * A.weight X + (B.indicator (x+r-n+y-x) * A.weight x + (A.indicator (x+r-n+y-Y) * (1-A.weight X) + (A.indicator (x+r-n+y-t) * B.weight t + (A.indicator (x+r-n+y-n) * B.weight n + (B.weight r + ((1-A.weight x) + (-1))))))) = 0
      linarith only [hv]
  · change B.indicator (X+Y-x) * A.weight x + (A.indicator (X+Y-t) * B.weight t + (A.indicator (X+Y-r) * B.weight r + (A.indicator (X+Y-n) * B.weight n + (A.indicator (X+Y-y) * (1-A.weight x) + (A.weight X * (1-A.weight X) + (-1)))))) = 0
    have h := s.equation s.hX s.hY
    rw [s.unif.swap.coeff (X+Y-x) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at h
    rw [show B.coeff (X+Y-X) = B.weight Y from by rw [show X+Y-X = Y by omega,Die.coeff_light s.hY]] at h
    have hA4 : A.indicator (X+Y-Y) = 0 := by
      refine Eq.trans (congrArg A.indicator ?_) (Die.indicator_light s.hX)
      omega
    rw [hA4] at h
    rw [wl,wr] at h
    linarith only [h]
  · change B.indicator (x+y-X) * A.weight X + (A.indicator (x+y-Y) * (1-A.weight X) + (A.indicator (x+y-t) * B.weight t + (A.indicator (x+y-r) * B.weight r + (A.indicator (x+y-n) * B.weight n + (A.weight x * (1-A.weight x) + (-1)))))) = 0
    have h := s.equation s.hx s.hy
    rw [show B.coeff (x+y-x) = B.weight y from by rw [show x+y-x = y by omega,Die.coeff_light s.hy]] at h
    rw [s.unif.swap.coeff (x+y-X) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at h
    have hA0 : A.indicator (x+y-y) = 0 := by
      refine Eq.trans (congrArg A.indicator ?_) (Die.indicator_light s.hx)
      omega
    rw [hA0] at h
    rw [wl,wr] at h
    linarith only [h]
  · change B.indicator (X+t-x) * A.weight x + (A.indicator (X+t-r) * B.weight r + (A.indicator (X+t-n) * B.weight n + (A.indicator (X+t-y) * (1-A.weight x) + (A.weight X * B.weight t + (-1))))) = 0
    have h := s.equation s.hX s.ht
    rw [s.unif.swap.coeff (X+t-x) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at h
    rw [show B.coeff (X+t-X) = B.weight t from by rw [show X+t-X = t by omega,Die.coeff_light s.ht]] at h
    have hA3 : A.indicator (X+t-t) = 0 := by
      refine Eq.trans (congrArg A.indicator ?_) (Die.indicator_light s.hX)
      omega
    rw [hA3] at h
    have hA4 : A.indicator (X+t-Y) = 0 := by
      refine Eq.trans (congrArg A.indicator ?_) (s.a1 _ s.ht)
      omega
    rw [hA4] at h
    rw [wl,wr] at h
    linarith only [h]
  · change B.indicator (X+r-x) * A.weight x + (A.indicator (X+r-t) * B.weight t + (A.indicator (X+r-n) * B.weight n + (A.indicator (X+r-y) * (1-A.weight x) + (A.weight X * B.weight r + (-1))))) = 0
    have h := s.equation s.hX s.hr
    rw [s.unif.swap.coeff (X+r-x) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at h
    rw [show B.coeff (X+r-X) = B.weight r from by rw [show X+r-X = r by omega,Die.coeff_light s.hr]] at h
    have hA2 : A.indicator (X+r-r) = 0 := by
      refine Eq.trans (congrArg A.indicator ?_) (Die.indicator_light s.hX)
      omega
    rw [hA2] at h
    have hA4 : A.indicator (X+r-Y) = 0 := by
      refine Eq.trans (congrArg A.indicator ?_) (s.a1 _ s.hr)
      omega
    rw [hA4] at h
    rw [wl,wr] at h
    linarith only [h]
  · change B.indicator (X+n-x) * A.weight x + (A.indicator (X+n-t) * B.weight t + (A.indicator (X+n-r) * B.weight r + (A.indicator (X+n-y) * (1-A.weight x) + (A.weight X * B.weight n + (-1))))) = 0
    have h := s.equation s.hX s.hn
    rw [s.unif.swap.coeff (X+n-x) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at h
    rw [show B.coeff (X+n-X) = B.weight n from by rw [show X+n-X = n by omega,Die.coeff_light s.hn]] at h
    have hA1 : A.indicator (X+n-n) = 0 := by
      refine Eq.trans (congrArg A.indicator ?_) (Die.indicator_light s.hX)
      omega
    rw [hA1] at h
    have hA4 : A.indicator (X+n-Y) = 0 := by
      refine Eq.trans (congrArg A.indicator ?_) (s.a1 _ s.hn)
      omega
    rw [hA4] at h
    rw [wl,wr] at h
    linarith only [h]
  · change B.indicator (x+t-X) * A.weight X + (A.indicator (x+t-Y) * (1-A.weight X) + (A.indicator (x+t-r) * B.weight r + (A.indicator (x+t-n) * B.weight n + (A.weight x * B.weight t + (-1))))) = 0
    have h := s.equation s.hx s.ht
    rw [show B.coeff (x+t-x) = B.weight t from by rw [show x+t-x = t by omega,Die.coeff_light s.ht]] at h
    rw [s.unif.swap.coeff (x+t-X) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at h
    have hA0 : A.indicator (x+t-y) = 0 := by
      refine Eq.trans (congrArg A.indicator ?_) (s.a0 _ s.ht)
      omega
    rw [hA0] at h
    have hA3 : A.indicator (x+t-t) = 0 := by
      refine Eq.trans (congrArg A.indicator ?_) (Die.indicator_light s.hx)
      omega
    rw [hA3] at h
    rw [wl,wr] at h
    linarith only [h]
  · change B.indicator (x+r-X) * A.weight X + (A.indicator (x+r-Y) * (1-A.weight X) + (A.indicator (x+r-t) * B.weight t + (A.indicator (x+r-n) * B.weight n + (A.weight x * B.weight r + (-1))))) = 0
    have h := s.equation s.hx s.hr
    rw [show B.coeff (x+r-x) = B.weight r from by rw [show x+r-x = r by omega,Die.coeff_light s.hr]] at h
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
  · change B.indicator (x+n-X) * A.weight X + (A.indicator (x+n-Y) * (1-A.weight X) + (A.indicator (x+n-t) * B.weight t + (A.indicator (x+n-r) * B.weight r + (A.weight x * B.weight n + (-1))))) = 0
    have h := s.equation s.hx s.hn
    rw [show B.coeff (x+n-x) = B.weight n from by rw [show x+n-x = n by omega,Die.coeff_light s.hn]] at h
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
  · change A.indicator (X+y-t) * B.weight t + (A.indicator (X+y-r) * B.weight r + (A.indicator (X+y-n) * B.weight n + (A.weight X * (1-A.weight x) + (-1)))) = 0
    have h := s.equation s.hX s.hy
    rw [s.unif.swap.coeff (X+y-x) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at h
    rw [show B.coeff (X+y-X) = B.weight y from by rw [show X+y-X = y by omega,Die.coeff_light s.hy]] at h
    have hA0 : A.indicator (X+y-y) = 0 := by
      refine Eq.trans (congrArg A.indicator ?_) (Die.indicator_light s.hX)
      omega
    rw [hA0] at h
    have hA4 : A.indicator (X+y-Y) = 0 := by
      refine Eq.trans (congrArg A.indicator ?_) (s.a1 _ s.hy)
      omega
    rw [hA4] at h
    have hB0 : B.indicator (X+y-x) = 0 := by
      refine Eq.trans (congrArg B.indicator ?_) (s.b0 _ s.hX)
      omega
    rw [hB0] at h
    rw [wl,wr] at h
    linarith only [h]
  · change A.indicator (x+Y-t) * B.weight t + (A.indicator (x+Y-r) * B.weight r + (A.indicator (x+Y-n) * B.weight n + (A.weight x * (1-A.weight X) + (-1)))) = 0
    have h := s.equation s.hx s.hY
    rw [show B.coeff (x+Y-x) = B.weight Y from by rw [show x+Y-x = Y by omega,Die.coeff_light s.hY]] at h
    rw [s.unif.swap.coeff (x+Y-X) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at h
    have hA0 : A.indicator (x+Y-y) = 0 := by
      refine Eq.trans (congrArg A.indicator ?_) (s.a0 _ s.hY)
      omega
    rw [hA0] at h
    have hA4 : A.indicator (x+Y-Y) = 0 := by
      refine Eq.trans (congrArg A.indicator ?_) (Die.indicator_light s.hx)
      omega
    rw [hA4] at h
    have hB1 : B.indicator (x+Y-X) = 0 := by
      refine Eq.trans (congrArg B.indicator ?_) (s.b1 _ s.hx)
      omega
    rw [hB1] at h
    rw [wl,wr] at h
    linarith only [h]

end TwoFive
end Letac.Wide
