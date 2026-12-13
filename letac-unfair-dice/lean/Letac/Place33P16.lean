module

public import Letac.Three
public import Letac.Check33P16

@[expose] public section
noncomputable section
namespace Letac.Grid
open Finset

namespace Three
variable {A B : Die} {x m X y n Y : ℤ} (s : Three A B x m X y n Y)
include s

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096


set_option linter.unusedVariables false in
theorem case16
    (e0 : x+n = m+y)
    (e1 : x+Y ≠ m+n)
    (e2 : x+n ≠ X+y)
    (e3 : x+Y = X+n)
    (e4 : m+n = X+y)
    (e5 : m+Y ≠ X+n)
    : False := by
  have lxm := s.xm
  have lmX := s.mX
  have lyn := s.yn
  have lnY := s.nY
  have spans := s.spans
  have wl : B.weight y = 1-A.weight x := by linarith only [s.left]
  have wr : B.weight Y = 1-A.weight X := by linarith only [s.right]
  apply g33p16 s.data (flags A B x m X y n Y) (fun i ↦ bits _ _ _ _ _ _ _ _ i)
  · simp [Ban,g33p16rules]
  · change A.weight X * B.weight n + (A.weight x * (1-A.weight X) + (-1)) = 0
    have h := s.equation s.hx s.hY
    rw [show B.coeff (x+Y-x) = B.weight Y from by rw [show x+Y-x = Y by omega,Die.coeff_light s.hY]] at h
    rw [s.unif.swap.coeff (x+Y-m) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at h
    rw [show B.coeff (x+Y-X) = B.weight n from by rw [show x+Y-X = n by omega,Die.coeff_light s.hn]] at h
    have hA0 : A.indicator (x+Y-y) = 0 := by
      convert s.a0 _ s.hY using 2
    rw [hA0] at h
    have hA1 : A.indicator (x+Y-n) = 0 := by
      convert Die.indicator_light s.hX using 2; omega
    rw [hA1] at h
    have hA2 : A.indicator (x+Y-Y) = 0 := by
      convert Die.indicator_light s.hx using 2; omega
    rw [hA2] at h
    have hB1 : B.indicator (x+Y-m) = 0 := by
      convert s.b0 _ s.hX using 2; omega
    rw [hB1] at h
    rw [wl,wr] at h
    linarith only [h]

end Three
end Letac.Grid
