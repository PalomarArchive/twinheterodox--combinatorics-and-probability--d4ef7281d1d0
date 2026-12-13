module

public import Letac.Three
public import Letac.Check33P0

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
theorem case0
    (e0 : x+n ≠ m+y)
    (e1 : x+Y ≠ m+n)
    (e2 : x+n ≠ X+y)
    (e3 : x+Y ≠ X+n)
    (e4 : m+n ≠ X+y)
    (e5 : m+Y ≠ X+n)
    : False := by
  have lxm := s.xm
  have lmX := s.mX
  have lyn := s.yn
  have lnY := s.nY
  have spans := s.spans
  have wl : B.weight y = 1-A.weight x := by linarith only [s.left]
  have wr : B.weight Y = 1-A.weight X := by linarith only [s.right]
  apply g33p0 s.data (flags A B x m X y n Y) (fun i ↦ bits _ _ _ _ _ _ _ _ i)
  · intro vs hvs
    simp only [g33p0rules,List.mem_cons,List.not_mem_nil,or_false] at hvs
    rcases hvs with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · intro h
      have hu : A.indicator (m+Y-n) = 1 := h 31 (by simp)
      have hv : B.indicator (x+n-m) = 1 := h 10 (by simp)
      exact separate s.unif s.hx s.hY (by omega) hu hv
    · intro h
      have hu : A.indicator (X+y-n) = 1 := h 37 (by simp)
      have hv : B.indicator (x+n-X) = 1 := h 11 (by simp)
      exact separate s.unif s.hx s.hy (by omega) hu hv
    · intro h
      have hu : A.indicator (m+Y-y) = 1 := h 30 (by simp)
      have hv : B.indicator (x+y-m) = 1 := h 4 (by simp)
      exact separate s.unif s.hx s.hY (by omega) hu hv
    · intro h
      have hu : A.indicator (x+y-n) = 1 := h 1 (by simp)
      have hv : B.indicator (m+n-x) = 1 := h 27 (by simp)
      exact separate s.unif s.hm s.hy (by omega) hu hv
    · intro h
      have hu : A.indicator (X+y-n) = 1 := h 37 (by simp)
      have hv : B.indicator (m+n-X) = 1 := h 29 (by simp)
      exact separate s.unif s.hm s.hy (by omega) hu hv
    · intro h
      have hu : A.indicator (m+n-y) = 1 := h 24 (by simp)
      have hv : B.indicator (x+y-m) = 1 := h 4 (by simp)
      exact separate s.unif s.hx s.hn (by omega) hu hv
    · intro h
      have hu : A.indicator (m+n-Y) = 1 := h 26 (by simp)
      have hv : B.indicator (x+Y-m) = 1 := h 16 (by simp)
      exact separate s.unif s.hx s.hn (by omega) hu hv
  · change B.indicator (x+Y-m) * A.weight m + (A.indicator (x+Y-n) * B.weight n + (A.weight x * (1-A.weight X) + (-1))) = 0
    have h := s.equation s.hx s.hY
    rw [show B.coeff (x+Y-x) = B.weight Y from by rw [show x+Y-x = Y by omega,Die.coeff_light s.hY]] at h
    rw [s.unif.swap.coeff (x+Y-m) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at h
    rw [s.unif.swap.coeff (x+Y-X) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at h
    have hA0 : A.indicator (x+Y-y) = 0 := by
      convert s.a0 _ s.hY using 2
    rw [hA0] at h
    have hA2 : A.indicator (x+Y-Y) = 0 := by
      convert Die.indicator_light s.hx using 2; omega
    rw [hA2] at h
    have hB2 : B.indicator (x+Y-X) = 0 := by
      convert s.b1 _ s.hx using 2; omega
    rw [hB2] at h
    rw [wl,wr] at h
    linarith only [h]
  · change B.indicator (X+y-m) * A.weight m + (A.indicator (X+y-n) * B.weight n + (A.weight X * (1-A.weight x) + (-1))) = 0
    have h := s.equation s.hX s.hy
    rw [s.unif.swap.coeff (X+y-x) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at h
    rw [s.unif.swap.coeff (X+y-m) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at h
    rw [show B.coeff (X+y-X) = B.weight y from by rw [show X+y-X = y by omega,Die.coeff_light s.hy]] at h
    have hA0 : A.indicator (X+y-y) = 0 := by
      convert Die.indicator_light s.hX using 2; omega
    rw [hA0] at h
    have hA2 : A.indicator (X+y-Y) = 0 := by
      convert s.a1 _ s.hy using 2
    rw [hA2] at h
    have hB0 : B.indicator (X+y-x) = 0 := by
      convert s.b0 _ s.hX using 2; omega
    rw [hB0] at h
    rw [wl,wr] at h
    linarith only [h]
  · change B.indicator (x+n-X) * A.weight X + (B.indicator (x+n-m) * A.weight m + (A.indicator (x+n-Y) * (1-A.weight X) + (A.weight x * B.weight n + (-1)))) = 0
    have h := s.equation s.hx s.hn
    rw [show B.coeff (x+n-x) = B.weight n from by rw [show x+n-x = n by omega,Die.coeff_light s.hn]] at h
    rw [s.unif.swap.coeff (x+n-m) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at h
    rw [s.unif.swap.coeff (x+n-X) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at h
    have hA0 : A.indicator (x+n-y) = 0 := by
      convert s.a0 _ s.hn using 2
    rw [hA0] at h
    have hA1 : A.indicator (x+n-n) = 0 := by
      convert Die.indicator_light s.hx using 2; omega
    rw [hA1] at h
    rw [wl,wr] at h
    linarith only [h]
  · change B.indicator (m+y-X) * A.weight X + (A.indicator (m+y-Y) * (1-A.weight X) + (A.indicator (m+y-n) * B.weight n + (A.weight m * (1-A.weight x) + (-1)))) = 0
    have h := s.equation s.hm s.hy
    rw [s.unif.swap.coeff (m+y-x) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at h
    rw [show B.coeff (m+y-m) = B.weight y from by rw [show m+y-m = y by omega,Die.coeff_light s.hy]] at h
    rw [s.unif.swap.coeff (m+y-X) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at h
    have hA0 : A.indicator (m+y-y) = 0 := by
      convert Die.indicator_light s.hm using 2; omega
    rw [hA0] at h
    have hB0 : B.indicator (m+y-x) = 0 := by
      convert s.b0 _ s.hm using 2; omega
    rw [hB0] at h
    rw [wl,wr] at h
    linarith only [h]
  · change B.indicator (m+Y-x) * A.weight x + (A.indicator (m+Y-n) * B.weight n + (A.indicator (m+Y-y) * (1-A.weight x) + (A.weight m * (1-A.weight X) + (-1)))) = 0
    have h := s.equation s.hm s.hY
    rw [s.unif.swap.coeff (m+Y-x) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at h
    rw [show B.coeff (m+Y-m) = B.weight Y from by rw [show m+Y-m = Y by omega,Die.coeff_light s.hY]] at h
    rw [s.unif.swap.coeff (m+Y-X) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at h
    have hA2 : A.indicator (m+Y-Y) = 0 := by
      convert Die.indicator_light s.hm using 2; omega
    rw [hA2] at h
    have hB2 : B.indicator (m+Y-X) = 0 := by
      convert s.b1 _ s.hm using 2; omega
    rw [hB2] at h
    rw [wl,wr] at h
    linarith only [h]
  · change B.indicator (X+n-m) * A.weight m + (B.indicator (X+n-x) * A.weight x + (A.indicator (X+n-y) * (1-A.weight x) + (A.weight X * B.weight n + (-1)))) = 0
    have h := s.equation s.hX s.hn
    rw [s.unif.swap.coeff (X+n-x) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at h
    rw [s.unif.swap.coeff (X+n-m) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at h
    rw [show B.coeff (X+n-X) = B.weight n from by rw [show X+n-X = n by omega,Die.coeff_light s.hn]] at h
    have hA1 : A.indicator (X+n-n) = 0 := by
      convert Die.indicator_light s.hX using 2; omega
    rw [hA1] at h
    have hA2 : A.indicator (X+n-Y) = 0 := by
      convert s.a1 _ s.hn using 2
    rw [hA2] at h
    rw [wl,wr] at h
    linarith only [h]
  · change B.indicator (x+y-X) * A.weight X + (B.indicator (x+y-m) * A.weight m + (A.indicator (x+y-Y) * (1-A.weight X) + (A.indicator (x+y-n) * B.weight n + (A.weight x * (1-A.weight x) + (-1))))) = 0
    have h := s.equation s.hx s.hy
    rw [show B.coeff (x+y-x) = B.weight y from by rw [show x+y-x = y by omega,Die.coeff_light s.hy]] at h
    rw [s.unif.swap.coeff (x+y-m) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at h
    rw [s.unif.swap.coeff (x+y-X) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at h
    have hA0 : A.indicator (x+y-y) = 0 := by
      convert Die.indicator_light s.hx using 2; omega
    rw [hA0] at h
    rw [wl,wr] at h
    linarith only [h]
  · change B.indicator (m+n-X) * A.weight X + (B.indicator (m+n-x) * A.weight x + (A.indicator (m+n-Y) * (1-A.weight X) + (A.indicator (m+n-y) * (1-A.weight x) + (A.weight m * B.weight n + (-1))))) = 0
    have h := s.equation s.hm s.hn
    rw [s.unif.swap.coeff (m+n-x) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at h
    rw [show B.coeff (m+n-m) = B.weight n from by rw [show m+n-m = n by omega,Die.coeff_light s.hn]] at h
    rw [s.unif.swap.coeff (m+n-X) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at h
    have hA1 : A.indicator (m+n-n) = 0 := by
      convert Die.indicator_light s.hm using 2; omega
    rw [hA1] at h
    rw [wl,wr] at h
    linarith only [h]
  · change B.indicator (X+Y-m) * A.weight m + (B.indicator (X+Y-x) * A.weight x + (A.indicator (X+Y-n) * B.weight n + (A.indicator (X+Y-y) * (1-A.weight x) + (A.weight X * (1-A.weight X) + (-1))))) = 0
    have h := s.equation s.hX s.hY
    rw [s.unif.swap.coeff (X+Y-x) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at h
    rw [s.unif.swap.coeff (X+Y-m) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at h
    rw [show B.coeff (X+Y-X) = B.weight Y from by rw [show X+Y-X = Y by omega,Die.coeff_light s.hY]] at h
    have hA2 : A.indicator (X+Y-Y) = 0 := by
      convert Die.indicator_light s.hX using 2; omega
    rw [hA2] at h
    rw [wl,wr] at h
    linarith only [h]

end Three
end Letac.Grid
