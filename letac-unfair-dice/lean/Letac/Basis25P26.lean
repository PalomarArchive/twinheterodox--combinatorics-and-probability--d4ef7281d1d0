module

public import Letac.Layouts
public import Letac.Atlas25P26

@[expose] public section
noncomputable section
namespace Letac.Wide
open Finset Grid

namespace TwoFive
variable {A B : Die} {x X y n r t Y : ℤ} (s : TwoFive A B x X y n r t Y)
include s

set_option maxHeartbeats 6000000
set_option maxRecDepth 4096


set_option linter.unusedVariables false in
theorem case26
    (e0 : x+n ≠ X+y)
    (e1 : x+r ≠ X+y)
    (e2 : x+t = X+y)
    (e3 : x+r ≠ X+n)
    (e4 : x+t ≠ X+n)
    (e5 : x+Y ≠ X+n)
    (e6 : x+t ≠ X+r)
    (e7 : x+Y ≠ X+r)
    (e8 : x+Y = X+t)
    : False := by
  have lxX := s.xX
  have lyn := s.yn
  have lnr := s.nr
  have lrt := s.rt
  have ltY := s.tY
  have spans := s.spans
  have wl : B.weight y = 1-A.weight x := by linarith only [s.left]
  have wr : B.weight Y = 1-A.weight X := by linarith only [s.right]
  apply w25p26end s.data (flags A B x X y n r t Y) (fun i ↦ bits _ _ _ _ _ _ _ _ _ i)
  · intro vs hvs
    simp only [w25p26direct,List.mem_cons,List.not_mem_nil,or_false] at hvs
    rcases hvs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · intro h
      have h0 : A.indicator (x+y-Y) = 1 := h 8 (by decide)
      have h1 : B.indicator (X+Y-x) = 1 := h 136 (by decide)
      exact Grid.separate s.unif s.hx s.ht (by omega) h0 h1
    · intro h
      have h0 : A.indicator (x+n-r) = 1 := h 18 (by decide)
      have h1 : B.indicator (X+r-x) = 1 := h 108 (by decide)
      exact Grid.separate s.unif s.hX s.hn (by omega) h0 h1
    · intro h
      have h0 : A.indicator (x+r-n) = 1 := h 30 (by decide)
      have h1 : B.indicator (X+n-x) = 1 := h 94 (by decide)
      exact Grid.separate s.unif s.hX s.hr (by omega) h0 h1
    · intro h
      have h0 : A.indicator (x+t-n) = 1 := h 44 (by decide)
      have h1 : B.indicator (X+n-x) = 1 := h 94 (by decide)
      exact Grid.separate s.unif s.hx s.hY (by omega) h0 h1
    · intro h
      have h0 : B.indicator (x+r-X) = 1 := h 40 (by decide)
      have h1 : A.indicator (x+t-n) = 1 := h 44 (by decide)
      have h2 : A.indicator (x+Y-n) = 1 := h 58 (by decide)
      exact mixed_separate s.unif s.hr (by omega) h2 h0 h1
    · intro h
      have h0 : A.indicator (x+r-n) = 1 := h 30 (by decide)
      have h1 : B.indicator (x+r-X) = 1 := h 40 (by decide)
      have h2 : A.indicator (x+t-n) = 1 := h 44 (by decide)
      exact mixed_separate s.unif s.hy (by omega) h2 h1 h0
    · intro h
      have h0 : B.indicator (x+y-X) = 1 := h 12 (by decide)
      have h1 : A.indicator (X+n-y) = 1 := h 84 (by decide)
      exact Grid.separate s.unif s.hx s.hn (by omega) h1 h0
    · intro h
      have h0 : A.indicator (x+t-n) = 1 := h 44 (by decide)
      have h1 : A.indicator (x+Y-n) = 1 := h 58 (by decide)
      have h2 : B.indicator (X+r-x) = 1 := h 108 (by decide)
      exact mixed_separate s.unif s.hr (by omega) h0 h2 h1
    · intro h
      have h0 : A.indicator (x+n-Y) = 1 := h 22 (by decide)
      have h1 : B.indicator (X+Y-x) = 1 := h 136 (by decide)
      exact Grid.separate s.unif s.hX s.hn (by omega) h0 h1
    · intro h
      have h0 : A.indicator (x+n-r) = 1 := h 18 (by decide)
      have h1 : A.indicator (x+n-Y) = 1 := h 22 (by decide)
      have h2 : B.indicator (x+r-X) = 1 := h 40 (by decide)
      exact mixed_separate s.unif s.ht (by omega) h0 h2 h1
    · intro h
      have h0 : B.indicator (x+n-X) = 1 := h 26 (by decide)
      have h1 : A.indicator (x+t-n) = 1 := h 44 (by decide)
      exact Grid.separate s.unif s.hx s.hy (by omega) h1 h0
    · intro h
      have h0 : B.indicator (x+r-X) = 1 := h 40 (by decide)
      have h1 : A.indicator (x+Y-r) = 1 := h 60 (by decide)
      exact Grid.separate s.unif s.hx s.ht (by omega) h1 h0
    · intro h
      have h0 : A.indicator (x+Y-r) = 1 := h 60 (by decide)
      have h1 : B.indicator (X+r-x) = 1 := h 108 (by decide)
      exact Grid.separate s.unif s.hX s.hY (by omega) h0 h1
    · intro h
      have h0 : B.indicator (x+y-X) = 1 := h 12 (by decide)
      have h1 : A.indicator (X+r-y) = 1 := h 98 (by decide)
      exact Grid.separate s.unif s.hx s.hr (by omega) h1 h0
    · intro h
      have h0 : A.indicator (x+Y-n) = 1 := h 58 (by decide)
      have h1 : B.indicator (X+n-x) = 1 := h 94 (by decide)
      exact Grid.separate s.unif s.hX s.hY (by omega) h0 h1
    · intro h
      have h0 : B.indicator (x+r-X) = 1 := h 40 (by decide)
      have h1 : A.indicator (x+t-r) = 1 := h 46 (by decide)
      exact Grid.separate s.unif s.hx s.hy (by omega) h1 h0
    · intro h
      have h0 : A.indicator (x+t-r) = 1 := h 46 (by decide)
      have h1 : B.indicator (X+r-x) = 1 := h 108 (by decide)
      exact Grid.separate s.unif s.hx s.hY (by omega) h0 h1
    · intro h
      have h0 : B.indicator (x+n-X) = 1 := h 26 (by decide)
      have h1 : A.indicator (x+Y-n) = 1 := h 58 (by decide)
      exact Grid.separate s.unif s.hx s.ht (by omega) h1 h0
    · intro h
      have h0 : A.indicator (x+t-r) = 1 := h 46 (by decide)
      have h1 : A.indicator (x+Y-r) = 1 := h 60 (by decide)
      have h2 : B.indicator (X+n-x) = 1 := h 94 (by decide)
      exact mixed_separate s.unif s.hn (by omega) h0 h2 h1
    · intro h
      have h0 : B.indicator (x+n-X) = 1 := h 26 (by decide)
      have h1 : A.indicator (x+t-r) = 1 := h 46 (by decide)
      have h2 : A.indicator (x+Y-r) = 1 := h 60 (by decide)
      exact mixed_separate s.unif s.hn (by omega) h2 h0 h1
    · intro h
      have h0 : A.indicator (x+n-r) = 1 := h 18 (by decide)
      have h1 : B.indicator (x+n-X) = 1 := h 26 (by decide)
      have h2 : A.indicator (x+t-r) = 1 := h 46 (by decide)
      exact mixed_separate s.unif s.hy (by omega) h2 h1 h0
  · simp
  · intro shift hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · intro hn
      have w0 : A.indicator (x+Y-n) = 1 := hn 58 (by decide)
      have u0 : A.indicator (x+Y-n+y-y) = 1 := by rw [show x+Y-n+y-y = x+Y-n by omega,w0]
      have w1 : A.indicator (x+t-n) = 1 := hn 44 (by decide)
      have u3 : A.indicator (x+Y-n+y-t) = 1 := by rw [show x+Y-n+y-t = x+t-n by omega,w1]
      have w2 : A.indicator (x+y-n) = 1 := hn 2 (by decide)
      have u4 : A.indicator (x+Y-n+y-Y) = 1 := by rw [show x+Y-n+y-Y = x+y-n by omega,w2]
      have ex5 : x+Y-n+y ≠ X+n := by
        intro he
        have hz : A.indicator (x+Y-n+y-t) = 0 := by
          refine Eq.trans (congrArg A.indicator ?_) (s.a0 _ s.hn)
          omega
        exact zero_ne_one (hz.symm.trans u3)
      have ex6 : x+Y-n+y ≠ X+r := by
        intro he
        have hz : A.indicator (x+Y-n+y-t) = 0 := by
          refine Eq.trans (congrArg A.indicator ?_) (s.a0 _ s.hr)
          omega
        exact zero_ne_one (hz.symm.trans u3)
      right
      have hv := s.expand _ (s.withUnit s.hy u0)
      rw [s.unif.swap.coeff (x+Y-n+y-x) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at hv
      rw [s.unif.swap.coeff (x+Y-n+y-X) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at hv
      rw [u0] at hv
      rw [u3] at hv
      rw [u4] at hv
      rw [wl,wr] at hv
      refine finish (addFree (addFree (addFree (addFree ((s.data.rep_mt.add (s.data.rep_mg.add (s.data.rep_mb.add s.data.rep_mI.neg))).init (f := literal (flags A B x X y n r t Y))) s.data.rep_md (A.indicator_cases (x+Y-n+y-n))) s.data.rep_me (A.indicator_cases (x+Y-n+y-r))) s.data.rep_ma (B.indicator_cases (x+Y-n+y-x))) s.data.rep_mc (B.indicator_cases (x+Y-n+y-X))) (by decide) ?_
      change B.indicator (x+Y-n+y-X) * A.weight X + (B.indicator (x+Y-n+y-x) * A.weight x + (A.indicator (x+Y-n+y-r) * B.weight r + (A.indicator (x+Y-n+y-n) * B.weight n + ((1-A.weight X) + (B.weight t + ((1-A.weight x) + (-1))))))) = 0
      linarith only [hv]
    · intro hn
      have w0 : A.indicator (X+Y-n) = 1 := hn 128 (by decide)
      have u0 : A.indicator (X+Y-n+y-y) = 1 := by rw [show X+Y-n+y-y = X+Y-n by omega,w0]
      have w1 : A.indicator (x+Y-n) = 1 := hn 58 (by decide)
      have u3 : A.indicator (X+Y-n+y-t) = 1 := by rw [show X+Y-n+y-t = x+Y-n by omega,w1]
      have w2 : A.indicator (x+t-n) = 1 := hn 44 (by decide)
      have u4 : A.indicator (X+Y-n+y-Y) = 1 := by rw [show X+Y-n+y-Y = x+t-n by omega,w2]
      right
      have hv := s.expand _ (s.withUnit s.hy u0)
      rw [s.unif.swap.coeff (X+Y-n+y-x) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at hv
      rw [s.unif.swap.coeff (X+Y-n+y-X) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at hv
      rw [u0] at hv
      rw [u3] at hv
      rw [u4] at hv
      rw [wl,wr] at hv
      refine finish (addFree (addFree (addFree (addFree ((s.data.rep_mt.add (s.data.rep_mg.add (s.data.rep_mb.add s.data.rep_mI.neg))).init (f := literal (flags A B x X y n r t Y))) s.data.rep_md (A.indicator_cases (X+Y-n+y-n))) s.data.rep_me (A.indicator_cases (X+Y-n+y-r))) s.data.rep_ma (B.indicator_cases (X+Y-n+y-x))) s.data.rep_mc (B.indicator_cases (X+Y-n+y-X))) (by decide) ?_
      change B.indicator (X+Y-n+y-X) * A.weight X + (B.indicator (X+Y-n+y-x) * A.weight x + (A.indicator (X+Y-n+y-r) * B.weight r + (A.indicator (X+Y-n+y-n) * B.weight n + ((1-A.weight X) + (B.weight t + ((1-A.weight x) + (-1))))))) = 0
      linarith only [hv]
    · intro hn
      have w0 : A.indicator (X+r-n) = 1 := hn 100 (by decide)
      have u0 : A.indicator (X+r-n+y-y) = 1 := by rw [show X+r-n+y-y = X+r-n by omega,w0]
      have w1 : A.indicator (x+t-n) = 1 := hn 44 (by decide)
      have u2 : A.indicator (X+r-n+y-r) = 1 := by rw [show X+r-n+y-r = x+t-n by omega,w1]
      have w2 : A.indicator (x+r-n) = 1 := hn 30 (by decide)
      have u3 : A.indicator (X+r-n+y-t) = 1 := by rw [show X+r-n+y-t = x+r-n by omega,w2]
      have ex5 : X+r-n+y ≠ X+n := by
        intro he
        have hz : A.indicator (X+r-n+y-t) = 0 := by
          refine Eq.trans (congrArg A.indicator ?_) (s.a0 _ s.hn)
          omega
        exact zero_ne_one (hz.symm.trans u3)
      right
      have hv := s.expand _ (s.withUnit s.hy u0)
      rw [s.unif.swap.coeff (X+r-n+y-x) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at hv
      rw [s.unif.swap.coeff (X+r-n+y-X) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at hv
      rw [u0] at hv
      rw [u2] at hv
      rw [u3] at hv
      rw [wl,wr] at hv
      refine finish (addFree (addFree (addFree (addFree ((s.data.rep_mg.add (s.data.rep_me.add (s.data.rep_mb.add s.data.rep_mI.neg))).init (f := literal (flags A B x X y n r t Y))) s.data.rep_md (A.indicator_cases (X+r-n+y-n))) s.data.rep_mt (A.indicator_cases (X+r-n+y-Y))) s.data.rep_ma (B.indicator_cases (X+r-n+y-x))) s.data.rep_mc (B.indicator_cases (X+r-n+y-X))) (by decide) ?_
      change B.indicator (X+r-n+y-X) * A.weight X + (B.indicator (X+r-n+y-x) * A.weight x + (A.indicator (X+r-n+y-Y) * (1-A.weight X) + (A.indicator (X+r-n+y-n) * B.weight n + (B.weight t + (B.weight r + ((1-A.weight x) + (-1))))))) = 0
      linarith only [hv]
    · intro hn
      have w0 : A.indicator (x+Y-n) = 1 := hn 58 (by decide)
      have u2 : A.indicator (x+Y-n+r-r) = 1 := by rw [show x+Y-n+r-r = x+Y-n by omega,w0]
      have w1 : A.indicator (X+r-n) = 1 := hn 100 (by decide)
      have u3 : A.indicator (x+Y-n+r-t) = 1 := by rw [show x+Y-n+r-t = X+r-n by omega,w1]
      have w2 : A.indicator (x+r-n) = 1 := hn 30 (by decide)
      have u4 : A.indicator (x+Y-n+r-Y) = 1 := by rw [show x+Y-n+r-Y = x+r-n by omega,w2]
      right
      have hv := s.expand _ (s.withUnit s.hr u2)
      rw [s.unif.swap.coeff (x+Y-n+r-x) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at hv
      rw [s.unif.swap.coeff (x+Y-n+r-X) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at hv
      rw [u2] at hv
      rw [u3] at hv
      rw [u4] at hv
      rw [wl,wr] at hv
      refine finish (addFree (addFree (addFree (addFree ((s.data.rep_mt.add (s.data.rep_mg.add (s.data.rep_me.add s.data.rep_mI.neg))).init (f := literal (flags A B x X y n r t Y))) s.data.rep_mb (A.indicator_cases (x+Y-n+r-y))) s.data.rep_md (A.indicator_cases (x+Y-n+r-n))) s.data.rep_ma (B.indicator_cases (x+Y-n+r-x))) s.data.rep_mc (B.indicator_cases (x+Y-n+r-X))) (by decide) ?_
      change B.indicator (x+Y-n+r-X) * A.weight X + (B.indicator (x+Y-n+r-x) * A.weight x + (A.indicator (x+Y-n+r-n) * B.weight n + (A.indicator (x+Y-n+r-y) * (1-A.weight x) + ((1-A.weight X) + (B.weight t + (B.weight r + (-1))))))) = 0
      linarith only [hv]
    · intro hn
      have w0 : A.indicator (X+n-r) = 1 := hn 88 (by decide)
      have u0 : A.indicator (X+n-r+y-y) = 1 := by rw [show X+n-r+y-y = X+n-r by omega,w0]
      have w1 : A.indicator (x+t-r) = 1 := hn 46 (by decide)
      have u1 : A.indicator (X+n-r+y-n) = 1 := by rw [show X+n-r+y-n = x+t-r by omega,w1]
      have w2 : A.indicator (x+n-r) = 1 := hn 18 (by decide)
      have u3 : A.indicator (X+n-r+y-t) = 1 := by rw [show X+n-r+y-t = x+n-r by omega,w2]
      have ex2 : X+n-r+y ≠ x+r := by
        intro he
        have hz : A.indicator (X+n-r+y-y) = 0 := by
          refine Eq.trans (congrArg A.indicator ?_) (s.a0 _ s.hr)
          omega
        exact zero_ne_one (hz.symm.trans u0)
      right
      have hv := s.expand _ (s.withUnit s.hy u0)
      rw [s.unif.swap.coeff (X+n-r+y-x) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at hv
      rw [s.unif.swap.coeff (X+n-r+y-X) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at hv
      rw [u0] at hv
      rw [u1] at hv
      rw [u3] at hv
      rw [wl,wr] at hv
      refine finish (addFree (addFree (addFree (addFree ((s.data.rep_mg.add (s.data.rep_md.add (s.data.rep_mb.add s.data.rep_mI.neg))).init (f := literal (flags A B x X y n r t Y))) s.data.rep_me (A.indicator_cases (X+n-r+y-r))) s.data.rep_mt (A.indicator_cases (X+n-r+y-Y))) s.data.rep_ma (B.indicator_cases (X+n-r+y-x))) s.data.rep_mc (B.indicator_cases (X+n-r+y-X))) (by decide) ?_
      change B.indicator (X+n-r+y-X) * A.weight X + (B.indicator (X+n-r+y-x) * A.weight x + (A.indicator (X+n-r+y-Y) * (1-A.weight X) + (A.indicator (X+n-r+y-r) * B.weight r + (B.weight t + (B.weight n + ((1-A.weight x) + (-1))))))) = 0
      linarith only [hv]
    · intro hn
      have w0 : A.indicator (X+Y-r) = 1 := hn 130 (by decide)
      have u0 : A.indicator (X+Y-r+y-y) = 1 := by rw [show X+Y-r+y-y = X+Y-r by omega,w0]
      have w1 : A.indicator (x+Y-r) = 1 := hn 60 (by decide)
      have u3 : A.indicator (X+Y-r+y-t) = 1 := by rw [show X+Y-r+y-t = x+Y-r by omega,w1]
      have w2 : A.indicator (x+t-r) = 1 := hn 46 (by decide)
      have u4 : A.indicator (X+Y-r+y-Y) = 1 := by rw [show X+Y-r+y-Y = x+t-r by omega,w2]
      right
      have hv := s.expand _ (s.withUnit s.hy u0)
      rw [s.unif.swap.coeff (X+Y-r+y-x) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at hv
      rw [s.unif.swap.coeff (X+Y-r+y-X) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at hv
      rw [u0] at hv
      rw [u3] at hv
      rw [u4] at hv
      rw [wl,wr] at hv
      refine finish (addFree (addFree (addFree (addFree ((s.data.rep_mt.add (s.data.rep_mg.add (s.data.rep_mb.add s.data.rep_mI.neg))).init (f := literal (flags A B x X y n r t Y))) s.data.rep_md (A.indicator_cases (X+Y-r+y-n))) s.data.rep_me (A.indicator_cases (X+Y-r+y-r))) s.data.rep_ma (B.indicator_cases (X+Y-r+y-x))) s.data.rep_mc (B.indicator_cases (X+Y-r+y-X))) (by decide) ?_
      change B.indicator (X+Y-r+y-X) * A.weight X + (B.indicator (X+Y-r+y-x) * A.weight x + (A.indicator (X+Y-r+y-r) * B.weight r + (A.indicator (X+Y-r+y-n) * B.weight n + ((1-A.weight X) + (B.weight t + ((1-A.weight x) + (-1))))))) = 0
      linarith only [hv]
    · intro hn
      have w0 : A.indicator (x+Y-r) = 1 := hn 60 (by decide)
      have u0 : A.indicator (x+Y-r+y-y) = 1 := by rw [show x+Y-r+y-y = x+Y-r by omega,w0]
      have w1 : A.indicator (x+t-r) = 1 := hn 46 (by decide)
      have u3 : A.indicator (x+Y-r+y-t) = 1 := by rw [show x+Y-r+y-t = x+t-r by omega,w1]
      have w2 : A.indicator (x+y-r) = 1 := hn 4 (by decide)
      have u4 : A.indicator (x+Y-r+y-Y) = 1 := by rw [show x+Y-r+y-Y = x+y-r by omega,w2]
      have ex5 : x+Y-r+y ≠ X+n := by
        intro he
        have hz : A.indicator (x+Y-r+y-t) = 0 := by
          refine Eq.trans (congrArg A.indicator ?_) (s.a0 _ s.hn)
          omega
        exact zero_ne_one (hz.symm.trans u3)
      have ex6 : x+Y-r+y ≠ X+r := by
        intro he
        have hz : A.indicator (x+Y-r+y-t) = 0 := by
          refine Eq.trans (congrArg A.indicator ?_) (s.a0 _ s.hr)
          omega
        exact zero_ne_one (hz.symm.trans u3)
      right
      have hv := s.expand _ (s.withUnit s.hy u0)
      rw [s.unif.swap.coeff (x+Y-r+y-x) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at hv
      rw [s.unif.swap.coeff (x+Y-r+y-X) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at hv
      rw [u0] at hv
      rw [u3] at hv
      rw [u4] at hv
      rw [wl,wr] at hv
      refine finish (addFree (addFree (addFree (addFree ((s.data.rep_mt.add (s.data.rep_mg.add (s.data.rep_mb.add s.data.rep_mI.neg))).init (f := literal (flags A B x X y n r t Y))) s.data.rep_md (A.indicator_cases (x+Y-r+y-n))) s.data.rep_me (A.indicator_cases (x+Y-r+y-r))) s.data.rep_ma (B.indicator_cases (x+Y-r+y-x))) s.data.rep_mc (B.indicator_cases (x+Y-r+y-X))) (by decide) ?_
      change B.indicator (x+Y-r+y-X) * A.weight X + (B.indicator (x+Y-r+y-x) * A.weight x + (A.indicator (x+Y-r+y-r) * B.weight r + (A.indicator (x+Y-r+y-n) * B.weight n + ((1-A.weight X) + (B.weight t + ((1-A.weight x) + (-1))))))) = 0
      linarith only [hv]
  · change B.indicator (X+Y-x) * A.weight x + (A.indicator (X+Y-r) * B.weight r + (A.indicator (X+Y-n) * B.weight n + (A.indicator (X+Y-y) * (1-A.weight x) + (A.weight X * (1-A.weight X) + (-1))))) = 0
    have h := s.equation s.hX s.hY
    rw [s.unif.swap.coeff (X+Y-x) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at h
    rw [show B.coeff (X+Y-X) = B.weight Y from by rw [show X+Y-X = Y by omega,Die.coeff_light s.hY]] at h
    have hA3 : A.indicator (X+Y-t) = 0 := by
      refine Eq.trans (congrArg A.indicator ?_) (s.a0 _ s.hY)
      omega
    rw [hA3] at h
    have hA4 : A.indicator (X+Y-Y) = 0 := by
      refine Eq.trans (congrArg A.indicator ?_) (Die.indicator_light s.hX)
      omega
    rw [hA4] at h
    rw [wl,wr] at h
    linarith only [h]
  · change B.indicator (x+y-X) * A.weight X + (A.indicator (x+y-Y) * (1-A.weight X) + (A.indicator (x+y-r) * B.weight r + (A.indicator (x+y-n) * B.weight n + (A.weight x * (1-A.weight x) + (-1))))) = 0
    have h := s.equation s.hx s.hy
    rw [show B.coeff (x+y-x) = B.weight y from by rw [show x+y-x = y by omega,Die.coeff_light s.hy]] at h
    rw [s.unif.swap.coeff (x+y-X) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at h
    have hA0 : A.indicator (x+y-y) = 0 := by
      refine Eq.trans (congrArg A.indicator ?_) (Die.indicator_light s.hx)
      omega
    rw [hA0] at h
    have hA3 : A.indicator (x+y-t) = 0 := by
      refine Eq.trans (congrArg A.indicator ?_) (s.a1 _ s.hy)
      omega
    rw [hA3] at h
    rw [wl,wr] at h
    linarith only [h]
  · change B.indicator (X+r-x) * A.weight x + (A.indicator (X+r-n) * B.weight n + (A.indicator (X+r-y) * (1-A.weight x) + (A.weight X * B.weight r + (-1)))) = 0
    have h := s.equation s.hX s.hr
    rw [s.unif.swap.coeff (X+r-x) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at h
    rw [show B.coeff (X+r-X) = B.weight r from by rw [show X+r-X = r by omega,Die.coeff_light s.hr]] at h
    have hA2 : A.indicator (X+r-r) = 0 := by
      refine Eq.trans (congrArg A.indicator ?_) (Die.indicator_light s.hX)
      omega
    rw [hA2] at h
    have hA3 : A.indicator (X+r-t) = 0 := by
      refine Eq.trans (congrArg A.indicator ?_) (s.a0 _ s.hr)
      omega
    rw [hA3] at h
    have hA4 : A.indicator (X+r-Y) = 0 := by
      refine Eq.trans (congrArg A.indicator ?_) (s.a1 _ s.hr)
      omega
    rw [hA4] at h
    rw [wl,wr] at h
    linarith only [h]
  · change B.indicator (X+n-x) * A.weight x + (A.indicator (X+n-r) * B.weight r + (A.indicator (X+n-y) * (1-A.weight x) + (A.weight X * B.weight n + (-1)))) = 0
    have h := s.equation s.hX s.hn
    rw [s.unif.swap.coeff (X+n-x) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at h
    rw [show B.coeff (X+n-X) = B.weight n from by rw [show X+n-X = n by omega,Die.coeff_light s.hn]] at h
    have hA1 : A.indicator (X+n-n) = 0 := by
      refine Eq.trans (congrArg A.indicator ?_) (Die.indicator_light s.hX)
      omega
    rw [hA1] at h
    have hA3 : A.indicator (X+n-t) = 0 := by
      refine Eq.trans (congrArg A.indicator ?_) (s.a0 _ s.hn)
      omega
    rw [hA3] at h
    have hA4 : A.indicator (X+n-Y) = 0 := by
      refine Eq.trans (congrArg A.indicator ?_) (s.a1 _ s.hn)
      omega
    rw [hA4] at h
    rw [wl,wr] at h
    linarith only [h]
  · change B.indicator (x+r-X) * A.weight X + (A.indicator (x+r-Y) * (1-A.weight X) + (A.indicator (x+r-n) * B.weight n + (A.weight x * B.weight r + (-1)))) = 0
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
    have hA3 : A.indicator (x+r-t) = 0 := by
      refine Eq.trans (congrArg A.indicator ?_) (s.a1 _ s.hr)
      omega
    rw [hA3] at h
    rw [wl,wr] at h
    linarith only [h]
  · change B.indicator (x+n-X) * A.weight X + (A.indicator (x+n-Y) * (1-A.weight X) + (A.indicator (x+n-r) * B.weight r + (A.weight x * B.weight n + (-1)))) = 0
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
    have hA3 : A.indicator (x+n-t) = 0 := by
      refine Eq.trans (congrArg A.indicator ?_) (s.a1 _ s.hn)
      omega
    rw [hA3] at h
    rw [wl,wr] at h
    linarith only [h]
  · change A.indicator (x+Y-r) * B.weight r + (A.indicator (x+Y-n) * B.weight n + (A.weight X * B.weight t + (A.weight x * (1-A.weight X) + (-1)))) = 0
    have h := s.equation s.hx s.hY
    rw [show B.coeff (x+Y-x) = B.weight Y from by rw [show x+Y-x = Y by omega,Die.coeff_light s.hY]] at h
    rw [show B.coeff (x+Y-X) = B.weight t from by rw [show x+Y-X = t by omega,Die.coeff_light s.ht]] at h
    have hA0 : A.indicator (x+Y-y) = 0 := by
      refine Eq.trans (congrArg A.indicator ?_) (s.a0 _ s.hY)
      omega
    rw [hA0] at h
    have hA3 : A.indicator (x+Y-t) = 0 := by
      refine Eq.trans (congrArg A.indicator ?_) (Die.indicator_light s.hX)
      omega
    rw [hA3] at h
    have hA4 : A.indicator (x+Y-Y) = 0 := by
      refine Eq.trans (congrArg A.indicator ?_) (Die.indicator_light s.hx)
      omega
    rw [hA4] at h
    rw [wl,wr] at h
    linarith only [h]
  · change A.indicator (x+t-r) * B.weight r + (A.indicator (x+t-n) * B.weight n + (A.weight X * (1-A.weight x) + (A.weight x * B.weight t + (-1)))) = 0
    have h := s.equation s.hx s.ht
    rw [show B.coeff (x+t-x) = B.weight t from by rw [show x+t-x = t by omega,Die.coeff_light s.ht]] at h
    rw [show B.coeff (x+t-X) = B.weight y from by rw [show x+t-X = y by omega,Die.coeff_light s.hy]] at h
    have hA0 : A.indicator (x+t-y) = 0 := by
      refine Eq.trans (congrArg A.indicator ?_) (Die.indicator_light s.hX)
      omega
    rw [hA0] at h
    have hA3 : A.indicator (x+t-t) = 0 := by
      refine Eq.trans (congrArg A.indicator ?_) (Die.indicator_light s.hx)
      omega
    rw [hA3] at h
    have hA4 : A.indicator (x+t-Y) = 0 := by
      refine Eq.trans (congrArg A.indicator ?_) (s.a1 _ s.hy)
      omega
    rw [hA4] at h
    rw [wl,wr] at h
    linarith only [h]

end TwoFive
end Letac.Wide
