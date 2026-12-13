module

public import Letac.Layouts
public import Letac.Atlas25P3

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
theorem case3
    (e0 : x+n ≠ X+y)
    (e1 : x+r ≠ X+y)
    (e2 : x+t ≠ X+y)
    (e3 : x+r = X+n)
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
  apply w25p3end s.data (flags A B x X y n r t Y) (fun i ↦ bits _ _ _ _ _ _ _ _ _ i)
  · intro vs hvs
    simp only [w25p3direct,List.mem_cons,List.not_mem_nil,or_false] at hvs
    rcases hvs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · intro h
      have h0 : A.indicator (x+t-r) = 1 := h 46 (by decide)
      have h1 : B.indicator (X+r-x) = 1 := h 108 (by decide)
      exact Grid.separate s.unif s.hX s.ht (by omega) h0 h1
    · intro h
      have h0 : 1 - A.indicator (x+t-n) = 1 := h 45 (by decide)
      have h1 : A.indicator (X+t-r) = 1 := h 116 (by decide)
      rw [show x+t-n = X+t-r by omega] at h0
      linarith only [h0,h1]
    · intro h
      have h0 : A.indicator (x+n-t) = 1 := h 20 (by decide)
      have h1 : B.indicator (X+t-x) = 1 := h 122 (by decide)
      exact Grid.separate s.unif s.hx s.hr (by omega) h0 h1
    · intro h
      have h0 : B.indicator (x+t-X) = 1 := h 54 (by decide)
      have h1 : A.indicator (X+r-n) = 1 := h 100 (by decide)
      exact Grid.separate s.unif s.hX s.ht (by omega) h1 h0
    · intro h
      have h0 : B.indicator (x+t-X) = 1 := h 54 (by decide)
      have h1 : A.indicator (X+r-t) = 1 := h 104 (by decide)
      exact Grid.separate s.unif s.hx s.hr (by omega) h1 h0
    · intro h
      have h0 : B.indicator (x+n-X) = 1 := h 26 (by decide)
      have h1 : A.indicator (X+y-n) = 1 := h 72 (by decide)
      exact Grid.separate s.unif s.hx s.hy (by omega) h1 h0
    · intro h
      have h0 : A.indicator (x+n-r) = 1 := h 18 (by decide)
      have h1 : B.indicator (X+r-x) = 1 := h 108 (by decide)
      exact Grid.separate s.unif s.hx s.hr (by omega) h0 h1
    · intro h
      have h0 : A.indicator (x+t-n) = 1 := h 44 (by decide)
      have h1 : 1 - A.indicator (X+t-r) = 1 := h 117 (by decide)
      rw [show x+t-n = X+t-r by omega] at h0
      linarith only [h0,h1]
    · intro h
      have h0 : A.indicator (x+n-r) = 1 := h 18 (by decide)
      have h1 : A.indicator (x+n-t) = 1 := h 20 (by decide)
      have h2 : B.indicator (x+t-X) = 1 := h 54 (by decide)
      exact mixed_separate s.unif s.hn (by omega) h1 h2 h0
    · intro h
      have h0 : B.indicator (x+n-X) = 1 := h 26 (by decide)
      have h1 : A.indicator (X+r-n) = 1 := h 100 (by decide)
      exact Grid.separate s.unif s.hx s.hr (by omega) h1 h0
    · intro h
      have h0 : A.indicator (x+n-t) = 1 := h 20 (by decide)
      have h1 : B.indicator (x+n-X) = 1 := h 26 (by decide)
      have h2 : B.indicator (x+t-X) = 1 := h 54 (by decide)
      exact mixed_separate s.unif.swap s.hx (by omega) h2 h0 h1
    · intro h
      have h0 : B.indicator (x+t-X) = 1 := h 54 (by decide)
      have h1 : A.indicator (X+y-t) = 1 := h 76 (by decide)
      exact Grid.separate s.unif s.hx s.hy (by omega) h1 h0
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
      have h0 : A.indicator (x+Y-t) = 1 := h 62 (by decide)
      have h1 : B.indicator (X+t-x) = 1 := h 122 (by decide)
      exact Grid.separate s.unif s.hX s.hY (by omega) h0 h1
    · intro h
      have h0 : A.indicator (x+n-r) = 1 := h 18 (by decide)
      have h1 : B.indicator (x+t-X) = 1 := h 54 (by decide)
      have h2 : A.indicator (x+Y-t) = 1 := h 62 (by decide)
      exact mixed_separate s.unif s.hY (by omega) h2 h1 h0
    · intro h
      have h0 : A.indicator (x+n-r) = 1 := h 18 (by decide)
      have h1 : B.indicator (X+t-x) = 1 := h 122 (by decide)
      exact Grid.separate s.unif s.hx s.ht (by omega) h0 h1
    · intro h
      have h0 : B.indicator (x+n-X) = 1 := h 26 (by decide)
      have h1 : B.indicator (x+t-X) = 1 := h 54 (by decide)
      have h2 : A.indicator (x+Y-n) = 1 := h 58 (by decide)
      have h3 : A.indicator (x+Y-t) = 1 := h 62 (by decide)
      exact units_separate s.unif (by omega) (by omega) h2 h0 h3 h1
    · intro h
      have h0 : B.indicator (x+t-X) = 1 := h 54 (by decide)
      have h1 : A.indicator (x+Y-r) = 1 := h 60 (by decide)
      have h2 : A.indicator (x+Y-t) = 1 := h 62 (by decide)
      exact mixed_separate s.unif s.hn (by omega) h2 h0 h1
    · intro h
      have h0 : A.indicator (x+r-t) = 1 := h 34 (by decide)
      have h1 : B.indicator (x+t-X) = 1 := h 54 (by decide)
      exact Grid.separate s.unif s.hx s.hn (by omega) h0 h1
    · intro h
      have h0 : A.indicator (x+r-t) = 1 := h 34 (by decide)
      have h1 : B.indicator (X+t-x) = 1 := h 122 (by decide)
      exact Grid.separate s.unif s.hX s.hr (by omega) h0 h1
    · intro h
      have h0 : A.indicator (x+n-t) = 1 := h 20 (by decide)
      have h1 : A.indicator (x+r-t) = 1 := h 34 (by decide)
      have h2 : B.indicator (X+r-x) = 1 := h 108 (by decide)
      exact mixed_separate s.unif s.hr (by omega) h0 h2 h1
    · intro h
      have h0 : B.indicator (x+n-X) = 1 := h 26 (by decide)
      have h1 : A.indicator (x+r-t) = 1 := h 34 (by decide)
      have h2 : A.indicator (X+r-t) = 1 := h 104 (by decide)
      exact mixed_separate s.unif s.hn (by omega) h2 h0 h1
    · intro h
      have h0 : B.indicator (x+n-X) = 1 := h 26 (by decide)
      have h1 : A.indicator (X+t-n) = 1 := h 114 (by decide)
      exact Grid.separate s.unif s.hx s.ht (by omega) h1 h0
    · intro h
      have h0 : A.indicator (x+n-t) = 1 := h 20 (by decide)
      have h1 : B.indicator (x+n-X) = 1 := h 26 (by decide)
      have h2 : A.indicator (x+r-t) = 1 := h 34 (by decide)
      exact mixed_separate s.unif s.hn (by omega) h2 h1 h0
    · intro h
      have h0 : A.indicator (X+y-n) = 1 := h 72 (by decide)
      have h1 : A.indicator (X+y-r) = 1 := h 74 (by decide)
      have h2 : B.indicator (X+r-x) = 1 := h 108 (by decide)
      exact mixed_separate s.unif s.hr (by omega) h1 h2 h0
    · intro h
      have h0 : A.indicator (x+n-r) = 1 := h 18 (by decide)
      have h1 : B.indicator (x+n-X) = 1 := h 26 (by decide)
      have h2 : A.indicator (x+Y-n) = 1 := h 58 (by decide)
      exact mixed_separate s.unif s.hY (by omega) h2 h1 h0
    · intro h
      have h0 : 1 - A.indicator (x+y-n) = 1 := h 3 (by decide)
      have h1 : A.indicator (X+y-r) = 1 := h 74 (by decide)
      rw [show x+y-n = X+y-r by omega] at h0
      linarith only [h0,h1]
    · intro h
      have h0 : B.indicator (x+y-X) = 1 := h 12 (by decide)
      have h1 : A.indicator (X+r-y) = 1 := h 98 (by decide)
      exact Grid.separate s.unif s.hx s.hr (by omega) h1 h0
    · intro h
      have h0 : A.indicator (x+n-r) = 1 := h 18 (by decide)
      have h1 : B.indicator (x+n-X) = 1 := h 26 (by decide)
      have h2 : A.indicator (X+y-r) = 1 := h 74 (by decide)
      exact mixed_separate s.unif s.hy (by omega) h2 h1 h0
    · intro h
      have h0 : B.indicator (x+n-X) = 1 := h 26 (by decide)
      have h1 : A.indicator (x+Y-n) = 1 := h 58 (by decide)
      have h2 : A.indicator (x+Y-r) = 1 := h 60 (by decide)
      exact mixed_separate s.unif s.hn (by omega) h1 h0 h2
    · intro h
      have h0 : A.indicator (x+Y-n) = 1 := h 58 (by decide)
      have h1 : 1 - A.indicator (X+Y-r) = 1 := h 131 (by decide)
      rw [show x+Y-n = X+Y-r by omega] at h0
      linarith only [h0,h1]
    · intro h
      have h0 : A.indicator (x+n-r) = 1 := h 18 (by decide)
      have h1 : B.indicator (X+Y-x) = 1 := h 136 (by decide)
      exact Grid.separate s.unif s.hx s.hY (by omega) h0 h1
    · intro h
      have h0 : A.indicator (x+n-Y) = 1 := h 22 (by decide)
      have h1 : B.indicator (X+Y-x) = 1 := h 136 (by decide)
      exact Grid.separate s.unif s.hx s.hr (by omega) h0 h1
    · intro h
      have h0 : A.indicator (x+y-n) = 1 := h 2 (by decide)
      have h1 : 1 - A.indicator (X+y-r) = 1 := h 75 (by decide)
      rw [show x+y-n = X+y-r by omega] at h0
      linarith only [h0,h1]
    · intro h
      have h0 : A.indicator (x+y-Y) = 1 := h 8 (by decide)
      have h1 : B.indicator (X+Y-x) = 1 := h 136 (by decide)
      exact Grid.separate s.unif s.hX s.hy (by omega) h0 h1
    · intro h
      have h0 : 1 - A.indicator (x+Y-n) = 1 := h 59 (by decide)
      have h1 : A.indicator (X+Y-r) = 1 := h 130 (by decide)
      rw [show x+Y-n = X+Y-r by omega] at h0
      linarith only [h0,h1]
    · intro h
      have h0 : A.indicator (x+n-r) = 1 := h 18 (by decide)
      have h1 : B.indicator (x+n-X) = 1 := h 26 (by decide)
      have h2 : A.indicator (x+t-n) = 1 := h 44 (by decide)
      exact mixed_separate s.unif s.ht (by omega) h2 h1 h0
    · intro h
      have h0 : B.indicator (x+y-X) = 1 := h 12 (by decide)
      have h1 : A.indicator (X+r-n) = 1 := h 100 (by decide)
      exact Grid.separate s.unif s.hX s.hy (by omega) h1 h0
    · intro h
      have h0 : B.indicator (x+n-X) = 1 := h 26 (by decide)
      have h1 : A.indicator (x+t-n) = 1 := h 44 (by decide)
      have h2 : A.indicator (x+t-r) = 1 := h 46 (by decide)
      exact mixed_separate s.unif s.hn (by omega) h1 h0 h2
  · simp
  · intro shift hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl|rfl|rfl|rfl|rfl|rfl
    · intro hn
      have w0 : A.indicator (X+r-n) = 1 := hn 100 (by decide)
      have u0 : A.indicator (X+r-n+y-y) = 1 := by rw [show X+r-n+y-y = X+r-n by omega,w0]
      have w1 : A.indicator (X+y-n) = 1 := hn 72 (by decide)
      have u2 : A.indicator (X+r-n+y-r) = 1 := by rw [show X+r-n+y-r = X+y-n by omega,w1]
      have d11 : B.indicator (X+r-n+y-X) = 0 := by
        refine Eq.trans (congrArg B.indicator ?_) (s.b0 _ s.hX)
        omega
      have ex1 : X+r-n+y ≠ x+n := by
        intro he
        have hz : A.indicator (X+r-n+y-y) = 0 := by
          refine Eq.trans (congrArg A.indicator ?_) (s.a0 _ s.hn)
          omega
        exact zero_ne_one (hz.symm.trans u0)
      have ex3 : X+r-n+y ≠ x+t := by
        intro he
        have hz : A.indicator (X+r-n+y-y) = 0 := by
          refine Eq.trans (congrArg A.indicator ?_) (s.a0 _ s.ht)
          omega
        exact zero_ne_one (hz.symm.trans u0)
      have ex4 : X+r-n+y ≠ x+Y := by
        intro he
        have hz : A.indicator (X+r-n+y-y) = 0 := by
          refine Eq.trans (congrArg A.indicator ?_) (s.a0 _ s.hY)
          omega
        exact zero_ne_one (hz.symm.trans u0)
      right
      have hv := s.expand _ (s.withUnit s.hy u0)
      rw [s.unif.swap.coeff (X+r-n+y-x) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at hv
      rw [s.unif.swap.coeff (X+r-n+y-X) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at hv
      rw [u0] at hv
      rw [u2] at hv
      rw [d11] at hv
      rw [wl,wr] at hv
      refine finish (addFree (addFree (addFree (addFree ((s.data.rep_me.add (s.data.rep_mb.add s.data.rep_mI.neg)).init (f := literal (flags A B x X y n r t Y))) s.data.rep_md (A.indicator_cases (X+r-n+y-n))) s.data.rep_mg (A.indicator_cases (X+r-n+y-t))) s.data.rep_mt (A.indicator_cases (X+r-n+y-Y))) s.data.rep_ma (B.indicator_cases (X+r-n+y-x))) (by decide) ?_
      change B.indicator (X+r-n+y-x) * A.weight x + (A.indicator (X+r-n+y-Y) * (1-A.weight X) + (A.indicator (X+r-n+y-t) * B.weight t + (A.indicator (X+r-n+y-n) * B.weight n + (B.weight r + ((1-A.weight x) + (-1)))))) = 0
      linarith only [hv]
    · intro hn
      have w0 : A.indicator (x+t-Y) = 1 := hn 50 (by decide)
      have u2 : A.indicator (x+t-Y+r-r) = 1 := by rw [show x+t-Y+r-r = x+t-Y by omega,w0]
      have d01 : A.indicator (x+t-Y+r-n) = 0 := by
        refine Eq.trans (congrArg A.indicator ?_) (s.a1 _ s.ht)
        omega
      have d03 : A.indicator (x+t-Y+r-t) = 0 := by
        refine Eq.trans (congrArg A.indicator ?_) (s.a1 _ s.hn)
        omega
      by_cases ex0 : x+t-Y+r = x+y
      · left
        refine ⟨[4, 3, 7],by decide,?_⟩
        intro j hj
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
        rcases hj with rfl|rfl|rfl
        · change A.indicator (x+y-r) = 1
          rw [show x+y-r = x+t-Y+r-r by omega,u2]
        · change 1 - A.indicator (x+y-n) = 1
          rw [show x+y-n = x+t-Y+r-n by omega,d01,sub_zero]
        · change 1 - A.indicator (x+y-t) = 1
          rw [show x+y-t = x+t-Y+r-t by omega,d03,sub_zero]
      by_cases ex5 : x+t-Y+r = X+y
      · left
        refine ⟨[74, 73, 77],by decide,?_⟩
        intro j hj
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
        rcases hj with rfl|rfl|rfl
        · change A.indicator (X+y-r) = 1
          rw [show X+y-r = x+t-Y+r-r by omega,u2]
        · change 1 - A.indicator (X+y-n) = 1
          rw [show X+y-n = x+t-Y+r-n by omega,d01,sub_zero]
        · change 1 - A.indicator (X+y-t) = 1
          rw [show X+y-t = x+t-Y+r-t by omega,d03,sub_zero]
      right
      have hv := s.expand _ (s.withUnit s.hr u2)
      rw [s.unif.swap.coeff (x+t-Y+r-x) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at hv
      rw [s.unif.swap.coeff (x+t-Y+r-X) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at hv
      rw [u2] at hv
      rw [d01] at hv
      rw [d03] at hv
      rw [wl,wr] at hv
      refine finish (addFree (addFree (addFree (addFree ((s.data.rep_me.add s.data.rep_mI.neg).init (f := literal (flags A B x X y n r t Y))) s.data.rep_mb (A.indicator_cases (x+t-Y+r-y))) s.data.rep_mt (A.indicator_cases (x+t-Y+r-Y))) s.data.rep_ma (B.indicator_cases (x+t-Y+r-x))) s.data.rep_mc (B.indicator_cases (x+t-Y+r-X))) (by decide) ?_
      change B.indicator (x+t-Y+r-X) * A.weight X + (B.indicator (x+t-Y+r-x) * A.weight x + (A.indicator (x+t-Y+r-Y) * (1-A.weight X) + (A.indicator (x+t-Y+r-y) * (1-A.weight x) + (B.weight r + (-1))))) = 0
      linarith only [hv]
    · intro hn
      have w0 : A.indicator (x+r-t) = 1 := hn 34 (by decide)
      have u0 : A.indicator (x+r-t+y-y) = 1 := by rw [show x+r-t+y-y = x+r-t by omega,w0]
      have w1 : A.indicator (X+y-t) = 1 := hn 76 (by decide)
      have u1 : A.indicator (x+r-t+y-n) = 1 := by rw [show x+r-t+y-n = X+y-t by omega,w1]
      have w2 : A.indicator (x+y-t) = 1 := hn 6 (by decide)
      have u2 : A.indicator (x+r-t+y-r) = 1 := by rw [show x+r-t+y-r = x+y-t by omega,w2]
      right
      have hv := s.expand _ (s.withUnit s.hy u0)
      rw [s.unif.swap.coeff (x+r-t+y-x) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at hv
      rw [s.unif.swap.coeff (x+r-t+y-X) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at hv
      rw [u0] at hv
      rw [u1] at hv
      rw [u2] at hv
      rw [wl,wr] at hv
      refine finish (addFree (addFree (addFree (addFree ((s.data.rep_me.add (s.data.rep_md.add (s.data.rep_mb.add s.data.rep_mI.neg))).init (f := literal (flags A B x X y n r t Y))) s.data.rep_mg (A.indicator_cases (x+r-t+y-t))) s.data.rep_mt (A.indicator_cases (x+r-t+y-Y))) s.data.rep_ma (B.indicator_cases (x+r-t+y-x))) s.data.rep_mc (B.indicator_cases (x+r-t+y-X))) (by decide) ?_
      change B.indicator (x+r-t+y-X) * A.weight X + (B.indicator (x+r-t+y-x) * A.weight x + (A.indicator (x+r-t+y-Y) * (1-A.weight X) + (A.indicator (x+r-t+y-t) * B.weight t + (B.weight r + (B.weight n + ((1-A.weight x) + (-1))))))) = 0
      linarith only [hv]
    · intro hn
      have w0 : A.indicator (x+Y-r) = 1 := hn 60 (by decide)
      have u1 : A.indicator (x+Y-r+n-n) = 1 := by rw [show x+Y-r+n-n = x+Y-r by omega,w0]
      have w1 : A.indicator (x+n-r) = 1 := hn 18 (by decide)
      have u4 : A.indicator (x+Y-r+n-Y) = 1 := by rw [show x+Y-r+n-Y = x+n-r by omega,w1]
      have d10 : B.indicator (x+Y-r+n-x) = 0 := by
        refine Eq.trans (congrArg B.indicator ?_) (s.b1 _ s.hx)
        omega
      have ex5 : x+Y-r+n ≠ X+y := by
        intro he
        have hz : A.indicator (x+Y-r+n-Y) = 0 := by
          refine Eq.trans (congrArg A.indicator ?_) (s.a1 _ s.hy)
          omega
        exact zero_ne_one (hz.symm.trans u4)
      have ex6 : x+Y-r+n ≠ X+r := by
        intro he
        have hz : A.indicator (x+Y-r+n-Y) = 0 := by
          refine Eq.trans (congrArg A.indicator ?_) (s.a1 _ s.hr)
          omega
        exact zero_ne_one (hz.symm.trans u4)
      have ex7 : x+Y-r+n ≠ X+t := by
        intro he
        have hz : A.indicator (x+Y-r+n-Y) = 0 := by
          refine Eq.trans (congrArg A.indicator ?_) (s.a1 _ s.ht)
          omega
        exact zero_ne_one (hz.symm.trans u4)
      right
      have hv := s.expand _ (s.withUnit s.hn u1)
      rw [s.unif.swap.coeff (x+Y-r+n-x) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at hv
      rw [s.unif.swap.coeff (x+Y-r+n-X) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at hv
      rw [u1] at hv
      rw [u4] at hv
      rw [d10] at hv
      rw [wl,wr] at hv
      refine finish (addFree (addFree (addFree (addFree ((s.data.rep_mt.add (s.data.rep_md.add s.data.rep_mI.neg)).init (f := literal (flags A B x X y n r t Y))) s.data.rep_mb (A.indicator_cases (x+Y-r+n-y))) s.data.rep_me (A.indicator_cases (x+Y-r+n-r))) s.data.rep_mg (A.indicator_cases (x+Y-r+n-t))) s.data.rep_mc (B.indicator_cases (x+Y-r+n-X))) (by decide) ?_
      change B.indicator (x+Y-r+n-X) * A.weight X + (A.indicator (x+Y-r+n-t) * B.weight t + (A.indicator (x+Y-r+n-r) * B.weight r + (A.indicator (x+Y-r+n-y) * (1-A.weight x) + ((1-A.weight X) + (B.weight n + (-1)))))) = 0
      linarith only [hv]
    · intro hn
      have w0 : A.indicator (x+y-Y) = 1 := hn 8 (by decide)
      have u2 : A.indicator (x+y-Y+r-r) = 1 := by rw [show x+y-Y+r-r = x+y-Y by omega,w0]
      have d00 : A.indicator (x+y-Y+r-y) = 0 := by
        refine Eq.trans (congrArg A.indicator ?_) (s.a1 _ s.hn)
        omega
      have d01 : A.indicator (x+y-Y+r-n) = 0 := by
        refine Eq.trans (congrArg A.indicator ?_) (s.a1 _ s.hy)
        omega
      right
      have hv := s.expand _ (s.withUnit s.hr u2)
      rw [s.unif.swap.coeff (x+y-Y+r-x) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at hv
      rw [s.unif.swap.coeff (x+y-Y+r-X) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at hv
      rw [u2] at hv
      rw [d00] at hv
      rw [d01] at hv
      rw [wl,wr] at hv
      refine finish (addFree (addFree (addFree (addFree ((s.data.rep_me.add s.data.rep_mI.neg).init (f := literal (flags A B x X y n r t Y))) s.data.rep_mg (A.indicator_cases (x+y-Y+r-t))) s.data.rep_mt (A.indicator_cases (x+y-Y+r-Y))) s.data.rep_ma (B.indicator_cases (x+y-Y+r-x))) s.data.rep_mc (B.indicator_cases (x+y-Y+r-X))) (by decide) ?_
      change B.indicator (x+y-Y+r-X) * A.weight X + (B.indicator (x+y-Y+r-x) * A.weight x + (A.indicator (x+y-Y+r-Y) * (1-A.weight X) + (A.indicator (x+y-Y+r-t) * B.weight t + (B.weight r + (-1))))) = 0
      linarith only [hv]
    · intro hn
      have w0 : A.indicator (X+Y-t) = 1 := hn 132 (by decide)
      have u1 : A.indicator (X+Y-t+n-n) = 1 := by rw [show X+Y-t+n-n = X+Y-t by omega,w0]
      have w1 : A.indicator (x+Y-t) = 1 := hn 62 (by decide)
      have u2 : A.indicator (X+Y-t+n-r) = 1 := by rw [show X+Y-t+n-r = x+Y-t by omega,w1]
      have w2 : A.indicator (x+r-t) = 1 := hn 34 (by decide)
      have u4 : A.indicator (X+Y-t+n-Y) = 1 := by rw [show X+Y-t+n-Y = x+r-t by omega,w2]
      by_cases ex3 : X+Y-t+n = x+t
      · left
        refine ⟨[44, 46, 50],by decide,?_⟩
        intro j hj
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
        rcases hj with rfl|rfl|rfl
        · change A.indicator (x+t-n) = 1
          rw [show x+t-n = X+Y-t+n-n by omega,u1]
        · change A.indicator (x+t-r) = 1
          rw [show x+t-r = X+Y-t+n-r by omega,u2]
        · change A.indicator (x+t-Y) = 1
          rw [show x+t-Y = X+Y-t+n-Y by omega,u4]
      have ex7 : X+Y-t+n ≠ X+t := by
        intro he
        have hz : A.indicator (X+Y-t+n-Y) = 0 := by
          refine Eq.trans (congrArg A.indicator ?_) (s.a1 _ s.ht)
          omega
        exact zero_ne_one (hz.symm.trans u4)
      right
      have hv := s.expand _ (s.withUnit s.hn u1)
      rw [s.unif.swap.coeff (X+Y-t+n-x) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at hv
      rw [s.unif.swap.coeff (X+Y-t+n-X) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at hv
      rw [u1] at hv
      rw [u2] at hv
      rw [u4] at hv
      rw [wl,wr] at hv
      refine finish (addFree (addFree (addFree (addFree ((s.data.rep_mt.add (s.data.rep_me.add (s.data.rep_md.add s.data.rep_mI.neg))).init (f := literal (flags A B x X y n r t Y))) s.data.rep_mb (A.indicator_cases (X+Y-t+n-y))) s.data.rep_mg (A.indicator_cases (X+Y-t+n-t))) s.data.rep_ma (B.indicator_cases (X+Y-t+n-x))) s.data.rep_mc (B.indicator_cases (X+Y-t+n-X))) (by decide) ?_
      change B.indicator (X+Y-t+n-X) * A.weight X + (B.indicator (X+Y-t+n-x) * A.weight x + (A.indicator (X+Y-t+n-t) * B.weight t + (A.indicator (X+Y-t+n-y) * (1-A.weight x) + ((1-A.weight X) + (B.weight r + (B.weight n + (-1))))))) = 0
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
  · change A.indicator (x+r-t) * B.weight t + (A.weight X * B.weight n + (A.weight x * B.weight r + (-1))) = 0
    have h := s.equation s.hx s.hr
    rw [show B.coeff (x+r-x) = B.weight r from by rw [show x+r-x = r by omega,Die.coeff_light s.hr]] at h
    rw [show B.coeff (x+r-X) = B.weight n from by rw [show x+r-X = n by omega,Die.coeff_light s.hn]] at h
    have hA0 : A.indicator (x+r-y) = 0 := by
      refine Eq.trans (congrArg A.indicator ?_) (s.a0 _ s.hr)
      omega
    rw [hA0] at h
    have hA1 : A.indicator (x+r-n) = 0 := by
      refine Eq.trans (congrArg A.indicator ?_) (Die.indicator_light s.hX)
      omega
    rw [hA1] at h
    have hA2 : A.indicator (x+r-r) = 0 := by
      refine Eq.trans (congrArg A.indicator ?_) (Die.indicator_light s.hx)
      omega
    rw [hA2] at h
    have hA4 : A.indicator (x+r-Y) = 0 := by
      refine Eq.trans (congrArg A.indicator ?_) (s.a1 _ s.hn)
      omega
    rw [hA4] at h
    rw [wl,wr] at h
    linarith only [h]

end TwoFive
end Letac.Wide
