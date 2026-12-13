module

public import Letac.Overlap
public import Letac.Check24P0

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
theorem case0
    (e0 : x+n ≠ X+y)
    (e1 : x+r ≠ X+y)
    (e2 : x+r ≠ X+n)
    (e3 : x+Y ≠ X+n)
    (e4 : x+Y ≠ X+r)
    : False := by
  have lxX := s.xX
  have lyn := s.yn
  have lnr := s.nr
  have lrY := s.rY
  have spans := s.spans
  have wl : B.weight y = 1-A.weight x := by linarith only [s.left]
  have wr : B.weight Y = 1-A.weight X := by linarith only [s.right]
  apply g24p0 s.data (flags A B x X y n r Y) (fun i ↦ bits _ _ _ _ _ _ _ _ i)
  · intro vs hvs
    simp only [g24p0rules,List.mem_cons,List.not_mem_nil,or_false] at hvs
    rcases hvs with rfl|rfl|rfl|rfl|rfl
    · intro h
      have hu : A.indicator (X+Y-r) = 1 := h 44 (by simp)
      have hv : B.indicator (x+r-X) = 1 := h 17 (by simp)
      exact separate s.unif s.hx s.hY (by omega) hu hv
    · intro h
      have hu : A.indicator (X+Y-n) = 1 := h 43 (by simp)
      have hv : B.indicator (x+n-X) = 1 := h 11 (by simp)
      exact separate s.unif s.hx s.hY (by omega) hu hv
    · intro h
      have hu : A.indicator (X+n-r) = 1 := h 32 (by simp)
      have hv : B.indicator (x+r-X) = 1 := h 17 (by simp)
      exact separate s.unif s.hx s.hn (by omega) hu hv
    · intro h
      have hu : A.indicator (x+r-n) = 1 := h 13 (by simp)
      have hv : B.indicator (X+n-x) = 1 := h 34 (by simp)
      exact separate s.unif s.hX s.hr (by omega) hu hv
    · intro h
      exact s.noOverlap e0 e1 e2 e3 e4
        (h 8 (by simp)) (h 9 (by simp)) (h 13 (by simp)) (h 15 (by simp))
        (h 19 (by simp)) (h 20 (by simp)) (h 25 (by simp)) (h 26 (by simp))
        (h 30 (by simp)) (h 32 (by simp)) (h 36 (by simp)) (h 37 (by simp))
  · change A.indicator (x+Y-r) * B.weight r + (A.indicator (x+Y-n) * B.weight n + (A.weight x * (1-A.weight X) + (-1))) = 0
    have h := s.equation s.hx s.hY
    rw [show B.coeff (x+Y-x) = B.weight Y from by rw [show x+Y-x = Y by omega,Die.coeff_light s.hY]] at h
    rw [s.unif.swap.coeff (x+Y-X) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at h
    have hA0 : A.indicator (x+Y-y) = 0 := by
      convert s.a0 _ s.hY using 2
    rw [hA0] at h
    have hA3 : A.indicator (x+Y-Y) = 0 := by
      convert Die.indicator_light s.hx using 2; omega
    rw [hA3] at h
    have hB1 : B.indicator (x+Y-X) = 0 := by
      convert s.b1 _ s.hx using 2; omega
    rw [hB1] at h
    rw [wl,wr] at h
    linarith only [h]
  · change A.indicator (X+y-r) * B.weight r + (A.indicator (X+y-n) * B.weight n + (A.weight X * (1-A.weight x) + (-1))) = 0
    have h := s.equation s.hX s.hy
    rw [s.unif.swap.coeff (X+y-x) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at h
    rw [show B.coeff (X+y-X) = B.weight y from by rw [show X+y-X = y by omega,Die.coeff_light s.hy]] at h
    have hA0 : A.indicator (X+y-y) = 0 := by
      convert Die.indicator_light s.hX using 2; omega
    rw [hA0] at h
    have hA3 : A.indicator (X+y-Y) = 0 := by
      convert s.a1 _ s.hy using 2
    rw [hA3] at h
    have hB0 : B.indicator (X+y-x) = 0 := by
      convert s.b0 _ s.hX using 2; omega
    rw [hB0] at h
    rw [wl,wr] at h
    linarith only [h]
  · change B.indicator (x+n-X) * A.weight X + (A.indicator (x+n-Y) * (1-A.weight X) + (A.indicator (x+n-r) * B.weight r + (A.weight x * B.weight n + (-1)))) = 0
    have h := s.equation s.hx s.hn
    rw [show B.coeff (x+n-x) = B.weight n from by rw [show x+n-x = n by omega,Die.coeff_light s.hn]] at h
    rw [s.unif.swap.coeff (x+n-X) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at h
    have hA0 : A.indicator (x+n-y) = 0 := by
      convert s.a0 _ s.hn using 2
    rw [hA0] at h
    have hA1 : A.indicator (x+n-n) = 0 := by
      convert Die.indicator_light s.hx using 2; omega
    rw [hA1] at h
    rw [wl,wr] at h
    linarith only [h]
  · change B.indicator (x+r-X) * A.weight X + (A.indicator (x+r-Y) * (1-A.weight X) + (A.indicator (x+r-n) * B.weight n + (A.weight x * B.weight r + (-1)))) = 0
    have h := s.equation s.hx s.hr
    rw [show B.coeff (x+r-x) = B.weight r from by rw [show x+r-x = r by omega,Die.coeff_light s.hr]] at h
    rw [s.unif.swap.coeff (x+r-X) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at h
    have hA0 : A.indicator (x+r-y) = 0 := by
      convert s.a0 _ s.hr using 2
    rw [hA0] at h
    have hA2 : A.indicator (x+r-r) = 0 := by
      convert Die.indicator_light s.hx using 2; omega
    rw [hA2] at h
    rw [wl,wr] at h
    linarith only [h]
  · change B.indicator (X+n-x) * A.weight x + (A.indicator (X+n-r) * B.weight r + (A.indicator (X+n-y) * (1-A.weight x) + (A.weight X * B.weight n + (-1)))) = 0
    have h := s.equation s.hX s.hn
    rw [s.unif.swap.coeff (X+n-x) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at h
    rw [show B.coeff (X+n-X) = B.weight n from by rw [show X+n-X = n by omega,Die.coeff_light s.hn]] at h
    have hA1 : A.indicator (X+n-n) = 0 := by
      convert Die.indicator_light s.hX using 2; omega
    rw [hA1] at h
    have hA3 : A.indicator (X+n-Y) = 0 := by
      convert s.a1 _ s.hn using 2
    rw [hA3] at h
    rw [wl,wr] at h
    linarith only [h]
  · change B.indicator (X+r-x) * A.weight x + (A.indicator (X+r-n) * B.weight n + (A.indicator (X+r-y) * (1-A.weight x) + (A.weight X * B.weight r + (-1)))) = 0
    have h := s.equation s.hX s.hr
    rw [s.unif.swap.coeff (X+r-x) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at h
    rw [show B.coeff (X+r-X) = B.weight r from by rw [show X+r-X = r by omega,Die.coeff_light s.hr]] at h
    have hA2 : A.indicator (X+r-r) = 0 := by
      convert Die.indicator_light s.hX using 2; omega
    rw [hA2] at h
    have hA3 : A.indicator (X+r-Y) = 0 := by
      convert s.a1 _ s.hr using 2
    rw [hA3] at h
    rw [wl,wr] at h
    linarith only [h]
  · change B.indicator (x+y-X) * A.weight X + (A.indicator (x+y-Y) * (1-A.weight X) + (A.indicator (x+y-r) * B.weight r + (A.indicator (x+y-n) * B.weight n + (A.weight x * (1-A.weight x) + (-1))))) = 0
    have h := s.equation s.hx s.hy
    rw [show B.coeff (x+y-x) = B.weight y from by rw [show x+y-x = y by omega,Die.coeff_light s.hy]] at h
    rw [s.unif.swap.coeff (x+y-X) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at h
    have hA0 : A.indicator (x+y-y) = 0 := by
      convert Die.indicator_light s.hx using 2; omega
    rw [hA0] at h
    rw [wl,wr] at h
    linarith only [h]
  · change B.indicator (X+Y-x) * A.weight x + (A.indicator (X+Y-r) * B.weight r + (A.indicator (X+Y-n) * B.weight n + (A.indicator (X+Y-y) * (1-A.weight x) + (A.weight X * (1-A.weight X) + (-1))))) = 0
    have h := s.equation s.hX s.hY
    rw [s.unif.swap.coeff (X+Y-x) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at h
    rw [show B.coeff (X+Y-X) = B.weight Y from by rw [show X+Y-X = Y by omega,Die.coeff_light s.hY]] at h
    have hA3 : A.indicator (X+Y-Y) = 0 := by
      convert Die.indicator_light s.hX using 2; omega
    rw [hA3] at h
    rw [wl,wr] at h
    linarith only [h]

end TwoFour
end Letac.Grid
