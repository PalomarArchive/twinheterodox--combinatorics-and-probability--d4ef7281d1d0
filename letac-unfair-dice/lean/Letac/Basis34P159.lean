module

public import Letac.Layouts
public import Letac.Atlas34P159

@[expose] public section
noncomputable section
namespace Letac.Wide
open Finset Grid

namespace ThreeFour
variable {A B : Die} {x m X y n r Y : ℤ} (s : ThreeFour A B x m X y n r Y)
include s

set_option maxHeartbeats 6000000
set_option maxRecDepth 4096


set_option linter.unusedVariables false in
theorem case159
    (e0 : x+n ≠ m+y)
    (e1 : x+r ≠ m+y)
    (e2 : x+Y ≠ m+y)
    (e3 : x+r ≠ m+n)
    (e4 : x+Y ≠ m+n)
    (e5 : x+Y = m+r)
    (e6 : x+n ≠ X+y)
    (e7 : x+r = X+y)
    (e8 : x+r ≠ X+n)
    (e9 : x+Y ≠ X+n)
    (e10 : x+Y ≠ X+r)
    (e11 : m+n ≠ X+y)
    (e12 : m+r ≠ X+y)
    (e13 : m+Y ≠ X+y)
    (e14 : m+r ≠ X+n)
    (e15 : m+Y = X+n)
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
  apply w34p159end s.data (flags A B x m X y n r Y) (fun i ↦ bits _ _ _ _ _ _ _ _ _ i)
  · intro vs hvs
    simp only [w34p159direct,List.mem_cons,List.not_mem_nil,or_false] at hvs
    rcases hvs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · intro h
      have h0 : 1 - A.indicator (x+n-Y) = 1 := h 21 (by decide)
      have h1 : A.indicator (m+y-r) = 1 := h 60 (by decide)
      rw [show x+n-Y = m+y-r by omega] at h0
      linarith only [h0,h1]
    · intro h
      have h0 : 1 - A.indicator (x+y-r) = 1 := h 5 (by decide)
      have h1 : A.indicator (m+y-Y) = 1 := h 62 (by decide)
      rw [show x+y-r = m+y-Y by omega] at h0
      linarith only [h0,h1]
    · intro h
      have h0 : A.indicator (x+n-r) = 1 := h 18 (by decide)
      have h1 : 1 - A.indicator (m+n-Y) = 1 := h 77 (by decide)
      rw [show x+n-r = m+n-Y by omega] at h0
      linarith only [h0,h1]
    · intro h
      have h0 : A.indicator (x+r-n) = 1 := h 30 (by decide)
      have h1 : B.indicator (m+n-x) = 1 := h 78 (by decide)
      exact Grid.separate s.unif s.hx s.hY (by omega) h0 h1
    · intro h
      have h0 : A.indicator (x+r-n) = 1 := h 30 (by decide)
      have h1 : B.indicator (m+n-X) = 1 := h 82 (by decide)
      exact Grid.separate s.unif s.hm s.hy (by omega) h0 h1
    · intro h
      have h0 : B.indicator (x+y-m) = 1 := h 10 (by decide)
      have h1 : A.indicator (m+Y-y) = 1 := h 98 (by decide)
      exact Grid.separate s.unif s.hx s.hY (by omega) h1 h0
    · intro h
      have h0 : B.indicator (x+y-X) = 1 := h 12 (by decide)
      have h1 : A.indicator (m+Y-y) = 1 := h 98 (by decide)
      exact Grid.separate s.unif s.hx s.hn (by omega) h1 h0
    · intro h
      have h0 : A.indicator (m+y-Y) = 1 := h 62 (by decide)
      have h1 : B.indicator (X+Y-x) = 1 := h 162 (by decide)
      exact Grid.separate s.unif s.hx s.hY (by omega) h0 h1
    · intro h
      have h0 : 1 - B.indicator (X+r-x) = 1 := h 149 (by decide)
      have h1 : B.indicator (X+Y-m) = 1 := h 164 (by decide)
      rw [show X+r-x = X+Y-m by omega] at h0
      linarith only [h0,h1]
    · intro h
      have h0 : A.indicator (x+n-r) = 1 := h 18 (by decide)
      have h1 : B.indicator (X+r-x) = 1 := h 148 (by decide)
      exact Grid.separate s.unif s.hm s.hY (by omega) h0 h1
    · intro h
      have h0 : A.indicator (x+n-r) = 1 := h 18 (by decide)
      have h1 : B.indicator (X+r-m) = 1 := h 150 (by decide)
      exact Grid.separate s.unif s.hx s.hY (by omega) h0 h1
    · intro h
      have h0 : B.indicator (m+y-X) = 1 := h 68 (by decide)
      have h1 : A.indicator (m+Y-y) = 1 := h 98 (by decide)
      exact Grid.separate s.unif s.hm s.hn (by omega) h1 h0
    · intro h
      have h0 : A.indicator (x+n-Y) = 1 := h 20 (by decide)
      have h1 : 1 - A.indicator (m+y-r) = 1 := h 61 (by decide)
      rw [show x+n-Y = m+y-r by omega] at h0
      linarith only [h0,h1]
    · intro h
      have h0 : A.indicator (x+y-r) = 1 := h 4 (by decide)
      have h1 : 1 - A.indicator (m+y-Y) = 1 := h 63 (by decide)
      rw [show x+y-r = m+y-Y by omega] at h0
      linarith only [h0,h1]
    · intro h
      have h0 : A.indicator (x+n-Y) = 1 := h 20 (by decide)
      have h1 : B.indicator (X+Y-x) = 1 := h 162 (by decide)
      exact Grid.separate s.unif s.hm s.hY (by omega) h0 h1
    · intro h
      have h0 : A.indicator (x+n-Y) = 1 := h 20 (by decide)
      have h1 : B.indicator (X+r-x) = 1 := h 148 (by decide)
      exact Grid.separate s.unif s.hx s.hY (by omega) h0 h1
    · intro h
      have h0 : A.indicator (x+n-Y) = 1 := h 20 (by decide)
      have h1 : B.indicator (X+r-m) = 1 := h 150 (by decide)
      exact Grid.separate s.unif s.hx s.hr (by omega) h0 h1
    · intro h
      have h0 : B.indicator (x+n-X) = 1 := h 26 (by decide)
      have h1 : A.indicator (x+r-n) = 1 := h 30 (by decide)
      exact Grid.separate s.unif s.hx s.hy (by omega) h1 h0
    · intro h
      have h0 : A.indicator (x+r-n) = 1 := h 30 (by decide)
      have h1 : B.indicator (m+Y-x) = 1 := h 106 (by decide)
      exact Grid.separate s.unif s.hX s.hr (by omega) h0 h1
    · intro h
      have h0 : B.indicator (x+r-m) = 1 := h 38 (by decide)
      have h1 : A.indicator (m+Y-y) = 1 := h 98 (by decide)
      exact Grid.separate s.unif s.hX s.hY (by omega) h1 h0
    · intro h
      have h0 : A.indicator (x+n-r) = 1 := h 18 (by decide)
      have h1 : B.indicator (x+r-m) = 1 := h 38 (by decide)
      exact Grid.separate s.unif s.hm s.hy (by omega) h0 h1
    · intro h
      have h0 : A.indicator (x+n-Y) = 1 := h 20 (by decide)
      have h1 : B.indicator (x+r-m) = 1 := h 38 (by decide)
      exact Grid.separate s.unif s.hx s.hy (by omega) h0 h1
  · simp
  · intro shift hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl
    · intro hn
      have w0 : A.indicator (X+r-y) = 1 := hn 140 (by decide)
      have u1 : A.indicator (X+r-y+n-n) = 1 := by rw [show X+r-y+n-n = X+r-y by omega,w0]
      have w1 : A.indicator (m+Y-y) = 1 := hn 98 (by decide)
      have u2 : A.indicator (X+r-y+n-r) = 1 := by rw [show X+r-y+n-r = m+Y-y by omega,w1]
      have d03 : A.indicator (X+r-y+n-Y) = 0 := by
        refine Eq.trans (congrArg A.indicator ?_) (s.a0 _ s.hY)
        omega
      right
      have hv := s.expand _ (s.withUnit s.hn u1)
      rw [s.unif.swap.coeff (X+r-y+n-x) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at hv
      rw [s.unif.swap.coeff (X+r-y+n-m) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at hv
      rw [s.unif.swap.coeff (X+r-y+n-X) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at hv
      rw [u1] at hv
      rw [u2] at hv
      rw [d03] at hv
      rw [wl,wr] at hv
      refine finish (addFree (addFree (addFree (addFree ((s.data.rep_mg.add (s.data.rep_me.add s.data.rep_mI.neg)).init (f := literal (flags A B x m X y n r Y))) s.data.rep_mb (A.indicator_cases (X+r-y+n-y))) s.data.rep_ma (B.indicator_cases (X+r-y+n-x))) s.data.rep_md (B.indicator_cases (X+r-y+n-m))) s.data.rep_mc (B.indicator_cases (X+r-y+n-X))) (by decide) ?_
      change B.indicator (X+r-y+n-X) * A.weight X + (B.indicator (X+r-y+n-m) * A.weight m + (B.indicator (X+r-y+n-x) * A.weight x + (A.indicator (X+r-y+n-y) * (1-A.weight x) + (B.weight r + (B.weight n + (-1)))))) = 0
      linarith only [hv]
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
  · change B.indicator (X+Y-m) * A.weight m + (B.indicator (X+Y-x) * A.weight x + (A.indicator (X+Y-n) * B.weight n + (A.indicator (X+Y-y) * (1-A.weight x) + (A.weight X * (1-A.weight X) + (-1))))) = 0
    have h := s.equation s.hX s.hY
    rw [s.unif.swap.coeff (X+Y-x) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at h
    rw [s.unif.swap.coeff (X+Y-m) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at h
    rw [show B.coeff (X+Y-X) = B.weight Y from by rw [show X+Y-X = Y by omega,Die.coeff_light s.hY]] at h
    have hA2 : A.indicator (X+Y-r) = 0 := by
      refine Eq.trans (congrArg A.indicator ?_) (s.a0 _ s.hY)
      omega
    rw [hA2] at h
    have hA3 : A.indicator (X+Y-Y) = 0 := by
      refine Eq.trans (congrArg A.indicator ?_) (Die.indicator_light s.hX)
      omega
    rw [hA3] at h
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
  · change B.indicator (m+y-X) * A.weight X + (A.indicator (m+y-Y) * (1-A.weight X) + (A.indicator (m+y-r) * B.weight r + (A.weight m * (1-A.weight x) + (-1)))) = 0
    have h := s.equation s.hm s.hy
    rw [s.unif.swap.coeff (m+y-x) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at h
    rw [show B.coeff (m+y-m) = B.weight y from by rw [show m+y-m = y by omega,Die.coeff_light s.hy]] at h
    rw [s.unif.swap.coeff (m+y-X) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at h
    have hA0 : A.indicator (m+y-y) = 0 := by
      refine Eq.trans (congrArg A.indicator ?_) (Die.indicator_light s.hm)
      omega
    rw [hA0] at h
    have hA1 : A.indicator (m+y-n) = 0 := by
      refine Eq.trans (congrArg A.indicator ?_) (s.a1 _ s.hy)
      omega
    rw [hA1] at h
    have hB0 : B.indicator (m+y-x) = 0 := by
      refine Eq.trans (congrArg B.indicator ?_) (s.b0 _ s.hm)
      omega
    rw [hB0] at h
    rw [wl,wr] at h
    linarith only [h]
  · change B.indicator (x+n-X) * A.weight X + (A.indicator (x+n-Y) * (1-A.weight X) + (A.indicator (x+n-r) * B.weight r + (A.weight x * B.weight n + (-1)))) = 0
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
    have hB1 : B.indicator (x+n-m) = 0 := by
      refine Eq.trans (congrArg B.indicator ?_) (s.b0 _ s.hm)
      omega
    rw [hB1] at h
    rw [wl,wr] at h
    linarith only [h]
  · change B.indicator (m+Y-x) * A.weight x + (A.indicator (m+Y-y) * (1-A.weight x) + (A.weight X * B.weight n + (A.weight m * (1-A.weight X) + (-1)))) = 0
    have h := s.equation s.hm s.hY
    rw [s.unif.swap.coeff (m+Y-x) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at h
    rw [show B.coeff (m+Y-m) = B.weight Y from by rw [show m+Y-m = Y by omega,Die.coeff_light s.hY]] at h
    rw [show B.coeff (m+Y-X) = B.weight n from by rw [show m+Y-X = n by omega,Die.coeff_light s.hn]] at h
    have hA1 : A.indicator (m+Y-n) = 0 := by
      refine Eq.trans (congrArg A.indicator ?_) (Die.indicator_light s.hX)
      omega
    rw [hA1] at h
    have hA2 : A.indicator (m+Y-r) = 0 := by
      refine Eq.trans (congrArg A.indicator ?_) (s.a0 _ s.hn)
      omega
    rw [hA2] at h
    have hA3 : A.indicator (m+Y-Y) = 0 := by
      refine Eq.trans (congrArg A.indicator ?_) (Die.indicator_light s.hm)
      omega
    rw [hA3] at h
    rw [wl,wr] at h
    linarith only [h]
  · change B.indicator (x+r-m) * A.weight m + (A.indicator (x+r-n) * B.weight n + (A.weight X * (1-A.weight x) + (A.weight x * B.weight r + (-1)))) = 0
    have h := s.equation s.hx s.hr
    rw [show B.coeff (x+r-x) = B.weight r from by rw [show x+r-x = r by omega,Die.coeff_light s.hr]] at h
    rw [s.unif.swap.coeff (x+r-m) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at h
    rw [show B.coeff (x+r-X) = B.weight y from by rw [show x+r-X = y by omega,Die.coeff_light s.hy]] at h
    have hA0 : A.indicator (x+r-y) = 0 := by
      refine Eq.trans (congrArg A.indicator ?_) (Die.indicator_light s.hX)
      omega
    rw [hA0] at h
    have hA2 : A.indicator (x+r-r) = 0 := by
      refine Eq.trans (congrArg A.indicator ?_) (Die.indicator_light s.hx)
      omega
    rw [hA2] at h
    have hA3 : A.indicator (x+r-Y) = 0 := by
      refine Eq.trans (congrArg A.indicator ?_) (s.a1 _ s.hy)
      omega
    rw [hA3] at h
    rw [wl,wr] at h
    linarith only [h]
  · change A.weight m * B.weight r + (A.weight x * (1-A.weight X) + (-1)) = 0
    have h := s.equation s.hx s.hY
    rw [show B.coeff (x+Y-x) = B.weight Y from by rw [show x+Y-x = Y by omega,Die.coeff_light s.hY]] at h
    rw [show B.coeff (x+Y-m) = B.weight r from by rw [show x+Y-m = r by omega,Die.coeff_light s.hr]] at h
    rw [s.unif.swap.coeff (x+Y-X) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at h
    have hA0 : A.indicator (x+Y-y) = 0 := by
      refine Eq.trans (congrArg A.indicator ?_) (s.a0 _ s.hY)
      omega
    rw [hA0] at h
    have hA1 : A.indicator (x+Y-n) = 0 := by
      refine Eq.trans (congrArg A.indicator ?_) (s.a1 _ s.hr)
      omega
    rw [hA1] at h
    have hA2 : A.indicator (x+Y-r) = 0 := by
      refine Eq.trans (congrArg A.indicator ?_) (Die.indicator_light s.hm)
      omega
    rw [hA2] at h
    have hA3 : A.indicator (x+Y-Y) = 0 := by
      refine Eq.trans (congrArg A.indicator ?_) (Die.indicator_light s.hx)
      omega
    rw [hA3] at h
    have hB2 : B.indicator (x+Y-X) = 0 := by
      refine Eq.trans (congrArg B.indicator ?_) (s.b0 _ s.hm)
      omega
    rw [hB2] at h
    rw [wl,wr] at h
    linarith only [h]

end ThreeFour
end Letac.Wide
