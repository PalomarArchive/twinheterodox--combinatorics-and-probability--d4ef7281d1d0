module

public import Letac.TwoFour
public import Letac.Check24P12

@[expose] public section
noncomputable section
namespace Letac.Grid
open Finset

namespace TwoFour
variable {A B : Die} {x X y n r Y : ℤ} (s : TwoFour A B x X y n r Y)
include s

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096


set_option linter.unusedVariables false in
theorem case12
    (e0 : x+n = X+y)
    (e1 : x+r ≠ X+y)
    (e2 : x+r = X+n)
    (e3 : x+Y ≠ X+n)
    (e4 : x+Y = X+r)
    : False := by
  have lxX := s.xX
  have lyn := s.yn
  have lnr := s.nr
  have lrY := s.rY
  have spans := s.spans
  have wl : B.weight y = 1-A.weight x := by linarith only [s.left]
  have wr : B.weight Y = 1-A.weight X := by linarith only [s.right]
  apply g24p12 s.data (flags A B x X y n r Y) (fun i ↦ bits _ _ _ _ _ _ _ _ i)
  · simp [Ban,g24p12rules]
  · change A.weight X * (1-A.weight x) + (A.weight x * B.weight n + (-1)) = 0
    have h := s.equation s.hx s.hn
    rw [show B.coeff (x+n-x) = B.weight n from by rw [show x+n-x = n by omega,Die.coeff_light s.hn]] at h
    rw [show B.coeff (x+n-X) = B.weight y from by rw [show x+n-X = y by omega,Die.coeff_light s.hy]] at h
    have hA0 : A.indicator (x+n-y) = 0 := by
      convert Die.indicator_light s.hX using 2; omega
    rw [hA0] at h
    have hA1 : A.indicator (x+n-n) = 0 := by
      convert Die.indicator_light s.hx using 2; omega
    rw [hA1] at h
    have hA2 : A.indicator (x+n-r) = 0 := by
      convert s.a1 _ s.hn using 2; omega
    rw [hA2] at h
    have hA3 : A.indicator (x+n-Y) = 0 := by
      convert s.a1 _ s.hy using 2; omega
    rw [hA3] at h
    rw [wl,wr] at h
    linarith only [h]

end TwoFour
end Letac.Grid
