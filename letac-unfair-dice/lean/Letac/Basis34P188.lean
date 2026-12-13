module

public import Letac.Layouts
public import Letac.Mass34P188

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
theorem case188
    (e0 : x+n ≠ m+y)
    (e1 : x+r ≠ m+y)
    (e2 : x+Y ≠ m+y)
    (e3 : x+r ≠ m+n)
    (e4 : x+Y ≠ m+n)
    (e5 : x+Y = m+r)
    (e6 : x+n = X+y)
    (e7 : x+r ≠ X+y)
    (e8 : x+r = X+n)
    (e9 : x+Y ≠ X+n)
    (e10 : x+Y ≠ X+r)
    (e11 : m+n ≠ X+y)
    (e12 : m+r ≠ X+y)
    (e13 : m+Y ≠ X+y)
    (e14 : m+r ≠ X+n)
    (e15 : m+Y ≠ X+n)
    (e16 : m+Y = X+r)
    : False := by
  have lxm := s.xm
  have lmX := s.mX
  have lyn := s.yn
  have lnr := s.nr
  have lrY := s.rY
  have spans := s.spans
  have wl : B.weight y = 1-A.weight x := by linarith only [s.left]
  have wr : B.weight Y = 1-A.weight X := by linarith only [s.right]
  apply w34p188 s.data (flags A B x m X y n r Y) (fun i ↦ bits _ _ _ _ _ _ _ _ _ i)
  · simp [Ban,w34p188rules]
  · change A.weight X * B.weight n + (A.weight x * B.weight r + (-1)) = 0
    have h := s.equation s.hx s.hr
    rw [show B.coeff (x+r-x) = B.weight r from by rw [show x+r-x = r by omega,Die.coeff_light s.hr]] at h
    rw [s.unif.swap.coeff (x+r-m) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at h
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
    have hA3 : A.indicator (x+r-Y) = 0 := by
      refine Eq.trans (congrArg A.indicator ?_) (s.a1 _ s.hn)
      omega
    rw [hA3] at h
    have hB1 : B.indicator (x+r-m) = 0 := by
      refine Eq.trans (congrArg B.indicator ?_) (s.b1 _ s.hx)
      omega
    rw [hB1] at h
    rw [wl,wr] at h
    linarith only [h]
  · change A.indicator (x+n-r) * B.weight r + (A.weight X * (1-A.weight x) + (A.weight x * B.weight n + (-1))) = 0
    have h := s.equation s.hx s.hn
    rw [show B.coeff (x+n-x) = B.weight n from by rw [show x+n-x = n by omega,Die.coeff_light s.hn]] at h
    rw [s.unif.swap.coeff (x+n-m) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at h
    rw [show B.coeff (x+n-X) = B.weight y from by rw [show x+n-X = y by omega,Die.coeff_light s.hy]] at h
    have hA0 : A.indicator (x+n-y) = 0 := by
      refine Eq.trans (congrArg A.indicator ?_) (Die.indicator_light s.hX)
      omega
    rw [hA0] at h
    have hA1 : A.indicator (x+n-n) = 0 := by
      refine Eq.trans (congrArg A.indicator ?_) (Die.indicator_light s.hx)
      omega
    rw [hA1] at h
    have hA3 : A.indicator (x+n-Y) = 0 := by
      refine Eq.trans (congrArg A.indicator ?_) (s.a1 _ s.hy)
      omega
    rw [hA3] at h
    have hB1 : B.indicator (x+n-m) = 0 := by
      refine Eq.trans (congrArg B.indicator ?_) (s.b0 _ s.hm)
      omega
    rw [hB1] at h
    rw [wl,wr] at h
    linarith only [h]

end ThreeFour
end Letac.Wide
