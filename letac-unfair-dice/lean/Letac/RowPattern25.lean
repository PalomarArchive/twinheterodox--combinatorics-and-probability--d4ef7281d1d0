module

public import Letac.FourRows
public import Letac.ShiftProof

@[expose] public section
noncomputable section
namespace Letac.Wide
open Finset Grid

namespace TwoFive
variable {A B : Die} {x X y n r t Y : ℤ} (s : TwoFive A B x X y n r t Y)
include s

set_option maxHeartbeats 12000000
set_option maxRecDepth 4096


set_option linter.unusedVariables false in
private theorem distinctRows
    (e0 : x+n ≠ X+y)
    (e1 : x+r ≠ X+y)
    (e2 : x+t ≠ X+y)
    (e3 : x+r ≠ X+n)
    (e4 : x+t ≠ X+n)
    (e5 : x+Y ≠ X+n)
    (e6 : x+t ≠ X+r)
    (e7 : x+Y ≠ X+r)
    (e8 : x+Y ≠ X+t)
    : distinctTotals A.light B.light := by
  have lxX := s.xX
  have lyn := s.yn
  have lnr := s.nr
  have lrt := s.rt
  have ltY := s.tY
  have spans := s.spans
  have nxY := s.yn.trans (s.nr.trans (s.rt.trans s.tY))
  rintro ⟨u,v⟩ hu ⟨w,z⟩ hw eq
  simp only [mem_coe,mem_product,s.al,s.bl,mem_insert,mem_singleton] at hu hw
  change u+v=w+z at eq
  apply Prod.ext <;> dsimp only <;> omega

set_option linter.unusedVariables false in
private theorem alt0row1
    (e0 : x+n ≠ X+y)
    (e1 : x+r ≠ X+y)
    (e2 : x+t ≠ X+y)
    (e3 : x+r ≠ X+n)
    (e4 : x+t ≠ X+n)
    (e5 : x+Y ≠ X+n)
    (e6 : x+t ≠ X+r)
    (e7 : x+Y ≠ X+r)
    (e8 : x+Y ≠ X+t)
    (hh : someCase (flags A B x X y n r t Y) [[18, 21, 23, 27], [19, 20, 23, 27], [19, 21, 22, 27]]) : rowSet A B x n (B.light.erase y) 1 := by
  have lxX := s.xX
  have lyn := s.yn
  have lnr := s.nr
  have lrt := s.rt
  have ltY := s.tY
  have spans := s.spans
  have nxY := s.yn.trans (s.nr.trans (s.rt.trans s.tY))
  have h := s.equation s.hx s.hn
  rw [show x+n-x = n by omega, Die.coeff_light s.hn] at h
  rw [s.unif.swap.coeff (x+n-X) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at h
  rw [s.a0 _ s.hn] at h
  rw [show x+n-n = x by omega,Die.indicator_light s.hx] at h
  obtain ⟨vs,hv,hg⟩ := hh
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl
  · refine ⟨{r},?_,?_,?_⟩
    · intro a ha
      simp only [s.bl,mem_insert,mem_singleton,mem_erase] at ha ⊢
      omega
    · rw [card_singleton]
    · rw [sum_singleton]
      have v0 : A.indicator (x+n-r) = 1 := hg 18 (by decide)
      have v1 : 1 - A.indicator (x+n-t) = 1 := hg 21 (by decide)
      have w1 : A.indicator (x+n-t) = 0 := by linarith only [v1]
      have v2 : 1 - A.indicator (x+n-Y) = 1 := hg 23 (by decide)
      have w2 : A.indicator (x+n-Y) = 0 := by linarith only [v2]
      have v3 : 1 - B.indicator (x+n-X) = 1 := hg 27 (by decide)
      have w3 : B.indicator (x+n-X) = 0 := by linarith only [v3]
      rw [v0,w1,w2,w3] at h
      linarith only [h]

  · refine ⟨{t},?_,?_,?_⟩
    · intro a ha
      simp only [s.bl,mem_insert,mem_singleton,mem_erase] at ha ⊢
      omega
    · rw [card_singleton]
    · rw [sum_singleton]
      have v0 : 1 - A.indicator (x+n-r) = 1 := hg 19 (by decide)
      have w0 : A.indicator (x+n-r) = 0 := by linarith only [v0]
      have v1 : A.indicator (x+n-t) = 1 := hg 20 (by decide)
      have v2 : 1 - A.indicator (x+n-Y) = 1 := hg 23 (by decide)
      have w2 : A.indicator (x+n-Y) = 0 := by linarith only [v2]
      have v3 : 1 - B.indicator (x+n-X) = 1 := hg 27 (by decide)
      have w3 : B.indicator (x+n-X) = 0 := by linarith only [v3]
      rw [w0,v1,w2,w3] at h
      linarith only [h]

  · refine ⟨{Y},?_,?_,?_⟩
    · intro a ha
      simp only [s.bl,mem_insert,mem_singleton,mem_erase] at ha ⊢
      omega
    · rw [card_singleton]
    · rw [sum_singleton]
      have v0 : 1 - A.indicator (x+n-r) = 1 := hg 19 (by decide)
      have w0 : A.indicator (x+n-r) = 0 := by linarith only [v0]
      have v1 : 1 - A.indicator (x+n-t) = 1 := hg 21 (by decide)
      have w1 : A.indicator (x+n-t) = 0 := by linarith only [v1]
      have v2 : A.indicator (x+n-Y) = 1 := hg 22 (by decide)
      have v3 : 1 - B.indicator (x+n-X) = 1 := hg 27 (by decide)
      have w3 : B.indicator (x+n-X) = 0 := by linarith only [v3]
      rw [w0,w1,v2,w3] at h
      linarith only [h]

set_option linter.unusedVariables false in
private theorem alt0row2
    (e0 : x+n ≠ X+y)
    (e1 : x+r ≠ X+y)
    (e2 : x+t ≠ X+y)
    (e3 : x+r ≠ X+n)
    (e4 : x+t ≠ X+n)
    (e5 : x+Y ≠ X+n)
    (e6 : x+t ≠ X+r)
    (e7 : x+Y ≠ X+r)
    (e8 : x+Y ≠ X+t)
    (hh : someCase (flags A B x X y n r t Y) [[30, 35, 37, 41], [31, 34, 37, 41], [31, 35, 36, 41]]) : rowSet A B x r (B.light.erase y) 1 := by
  have lxX := s.xX
  have lyn := s.yn
  have lnr := s.nr
  have lrt := s.rt
  have ltY := s.tY
  have spans := s.spans
  have nxY := s.yn.trans (s.nr.trans (s.rt.trans s.tY))
  have h := s.equation s.hx s.hr
  rw [show x+r-x = r by omega, Die.coeff_light s.hr] at h
  rw [s.unif.swap.coeff (x+r-X) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at h
  rw [s.a0 _ s.hr] at h
  rw [show x+r-r = x by omega,Die.indicator_light s.hx] at h
  obtain ⟨vs,hv,hg⟩ := hh
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl
  · refine ⟨{n},?_,?_,?_⟩
    · intro a ha
      simp only [s.bl,mem_insert,mem_singleton,mem_erase] at ha ⊢
      omega
    · rw [card_singleton]
    · rw [sum_singleton]
      have v0 : A.indicator (x+r-n) = 1 := hg 30 (by decide)
      have v1 : 1 - A.indicator (x+r-t) = 1 := hg 35 (by decide)
      have w1 : A.indicator (x+r-t) = 0 := by linarith only [v1]
      have v2 : 1 - A.indicator (x+r-Y) = 1 := hg 37 (by decide)
      have w2 : A.indicator (x+r-Y) = 0 := by linarith only [v2]
      have v3 : 1 - B.indicator (x+r-X) = 1 := hg 41 (by decide)
      have w3 : B.indicator (x+r-X) = 0 := by linarith only [v3]
      rw [v0,w1,w2,w3] at h
      linarith only [h]

  · refine ⟨{t},?_,?_,?_⟩
    · intro a ha
      simp only [s.bl,mem_insert,mem_singleton,mem_erase] at ha ⊢
      omega
    · rw [card_singleton]
    · rw [sum_singleton]
      have v0 : 1 - A.indicator (x+r-n) = 1 := hg 31 (by decide)
      have w0 : A.indicator (x+r-n) = 0 := by linarith only [v0]
      have v1 : A.indicator (x+r-t) = 1 := hg 34 (by decide)
      have v2 : 1 - A.indicator (x+r-Y) = 1 := hg 37 (by decide)
      have w2 : A.indicator (x+r-Y) = 0 := by linarith only [v2]
      have v3 : 1 - B.indicator (x+r-X) = 1 := hg 41 (by decide)
      have w3 : B.indicator (x+r-X) = 0 := by linarith only [v3]
      rw [w0,v1,w2,w3] at h
      linarith only [h]

  · refine ⟨{Y},?_,?_,?_⟩
    · intro a ha
      simp only [s.bl,mem_insert,mem_singleton,mem_erase] at ha ⊢
      omega
    · rw [card_singleton]
    · rw [sum_singleton]
      have v0 : 1 - A.indicator (x+r-n) = 1 := hg 31 (by decide)
      have w0 : A.indicator (x+r-n) = 0 := by linarith only [v0]
      have v1 : 1 - A.indicator (x+r-t) = 1 := hg 35 (by decide)
      have w1 : A.indicator (x+r-t) = 0 := by linarith only [v1]
      have v2 : A.indicator (x+r-Y) = 1 := hg 36 (by decide)
      have v3 : 1 - B.indicator (x+r-X) = 1 := hg 41 (by decide)
      have w3 : B.indicator (x+r-X) = 0 := by linarith only [v3]
      rw [w0,w1,v2,w3] at h
      linarith only [h]

set_option linter.unusedVariables false in
private theorem alt0row3
    (e0 : x+n ≠ X+y)
    (e1 : x+r ≠ X+y)
    (e2 : x+t ≠ X+y)
    (e3 : x+r ≠ X+n)
    (e4 : x+t ≠ X+n)
    (e5 : x+Y ≠ X+n)
    (e6 : x+t ≠ X+r)
    (e7 : x+Y ≠ X+r)
    (e8 : x+Y ≠ X+t)
    (hh : someCase (flags A B x X y n r t Y) [[44, 47, 51, 55], [45, 46, 51, 55], [45, 47, 50, 55]]) : rowSet A B x t (B.light.erase y) 1 := by
  have lxX := s.xX
  have lyn := s.yn
  have lnr := s.nr
  have lrt := s.rt
  have ltY := s.tY
  have spans := s.spans
  have nxY := s.yn.trans (s.nr.trans (s.rt.trans s.tY))
  have h := s.equation s.hx s.ht
  rw [show x+t-x = t by omega, Die.coeff_light s.ht] at h
  rw [s.unif.swap.coeff (x+t-X) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at h
  rw [s.a0 _ s.ht] at h
  rw [show x+t-t = x by omega,Die.indicator_light s.hx] at h
  obtain ⟨vs,hv,hg⟩ := hh
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl
  · refine ⟨{n},?_,?_,?_⟩
    · intro a ha
      simp only [s.bl,mem_insert,mem_singleton,mem_erase] at ha ⊢
      omega
    · rw [card_singleton]
    · rw [sum_singleton]
      have v0 : A.indicator (x+t-n) = 1 := hg 44 (by decide)
      have v1 : 1 - A.indicator (x+t-r) = 1 := hg 47 (by decide)
      have w1 : A.indicator (x+t-r) = 0 := by linarith only [v1]
      have v2 : 1 - A.indicator (x+t-Y) = 1 := hg 51 (by decide)
      have w2 : A.indicator (x+t-Y) = 0 := by linarith only [v2]
      have v3 : 1 - B.indicator (x+t-X) = 1 := hg 55 (by decide)
      have w3 : B.indicator (x+t-X) = 0 := by linarith only [v3]
      rw [v0,w1,w2,w3] at h
      linarith only [h]

  · refine ⟨{r},?_,?_,?_⟩
    · intro a ha
      simp only [s.bl,mem_insert,mem_singleton,mem_erase] at ha ⊢
      omega
    · rw [card_singleton]
    · rw [sum_singleton]
      have v0 : 1 - A.indicator (x+t-n) = 1 := hg 45 (by decide)
      have w0 : A.indicator (x+t-n) = 0 := by linarith only [v0]
      have v1 : A.indicator (x+t-r) = 1 := hg 46 (by decide)
      have v2 : 1 - A.indicator (x+t-Y) = 1 := hg 51 (by decide)
      have w2 : A.indicator (x+t-Y) = 0 := by linarith only [v2]
      have v3 : 1 - B.indicator (x+t-X) = 1 := hg 55 (by decide)
      have w3 : B.indicator (x+t-X) = 0 := by linarith only [v3]
      rw [w0,v1,w2,w3] at h
      linarith only [h]

  · refine ⟨{Y},?_,?_,?_⟩
    · intro a ha
      simp only [s.bl,mem_insert,mem_singleton,mem_erase] at ha ⊢
      omega
    · rw [card_singleton]
    · rw [sum_singleton]
      have v0 : 1 - A.indicator (x+t-n) = 1 := hg 45 (by decide)
      have w0 : A.indicator (x+t-n) = 0 := by linarith only [v0]
      have v1 : 1 - A.indicator (x+t-r) = 1 := hg 47 (by decide)
      have w1 : A.indicator (x+t-r) = 0 := by linarith only [v1]
      have v2 : A.indicator (x+t-Y) = 1 := hg 50 (by decide)
      have v3 : 1 - B.indicator (x+t-X) = 1 := hg 55 (by decide)
      have w3 : B.indicator (x+t-X) = 0 := by linarith only [v3]
      rw [w0,w1,v2,w3] at h
      linarith only [h]

set_option linter.unusedVariables false in
private theorem alt0row4
    (e0 : x+n ≠ X+y)
    (e1 : x+r ≠ X+y)
    (e2 : x+t ≠ X+y)
    (e3 : x+r ≠ X+n)
    (e4 : x+t ≠ X+n)
    (e5 : x+Y ≠ X+n)
    (e6 : x+t ≠ X+r)
    (e7 : x+Y ≠ X+r)
    (e8 : x+Y ≠ X+t)
    (hh : someCase (flags A B x X y n r t Y) [[58, 61, 63], [59, 60, 63], [59, 61, 62]]) : rowSet A B x Y (B.light.erase y) 1 := by
  have lxX := s.xX
  have lyn := s.yn
  have lnr := s.nr
  have lrt := s.rt
  have ltY := s.tY
  have spans := s.spans
  have nxY := s.yn.trans (s.nr.trans (s.rt.trans s.tY))
  have h := s.equation s.hx s.hY
  rw [show x+Y-x = Y by omega, Die.coeff_light s.hY] at h
  rw [s.unif.swap.coeff (x+Y-X) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at h
  rw [show x+Y-X = Y+x-X by omega,s.b1 _ s.hx] at h
  rw [s.a0 _ s.hY] at h
  rw [show x+Y-Y = x by omega,Die.indicator_light s.hx] at h
  obtain ⟨vs,hv,hg⟩ := hh
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl
  · refine ⟨{n},?_,?_,?_⟩
    · intro a ha
      simp only [s.bl,mem_insert,mem_singleton,mem_erase] at ha ⊢
      omega
    · rw [card_singleton]
    · rw [sum_singleton]
      have v0 : A.indicator (x+Y-n) = 1 := hg 58 (by decide)
      have v1 : 1 - A.indicator (x+Y-r) = 1 := hg 61 (by decide)
      have w1 : A.indicator (x+Y-r) = 0 := by linarith only [v1]
      have v2 : 1 - A.indicator (x+Y-t) = 1 := hg 63 (by decide)
      have w2 : A.indicator (x+Y-t) = 0 := by linarith only [v2]
      rw [v0,w1,w2] at h
      linarith only [h]

  · refine ⟨{r},?_,?_,?_⟩
    · intro a ha
      simp only [s.bl,mem_insert,mem_singleton,mem_erase] at ha ⊢
      omega
    · rw [card_singleton]
    · rw [sum_singleton]
      have v0 : 1 - A.indicator (x+Y-n) = 1 := hg 59 (by decide)
      have w0 : A.indicator (x+Y-n) = 0 := by linarith only [v0]
      have v1 : A.indicator (x+Y-r) = 1 := hg 60 (by decide)
      have v2 : 1 - A.indicator (x+Y-t) = 1 := hg 63 (by decide)
      have w2 : A.indicator (x+Y-t) = 0 := by linarith only [v2]
      rw [w0,v1,w2] at h
      linarith only [h]

  · refine ⟨{t},?_,?_,?_⟩
    · intro a ha
      simp only [s.bl,mem_insert,mem_singleton,mem_erase] at ha ⊢
      omega
    · rw [card_singleton]
    · rw [sum_singleton]
      have v0 : 1 - A.indicator (x+Y-n) = 1 := hg 59 (by decide)
      have w0 : A.indicator (x+Y-n) = 0 := by linarith only [v0]
      have v1 : 1 - A.indicator (x+Y-r) = 1 := hg 61 (by decide)
      have w1 : A.indicator (x+Y-r) = 0 := by linarith only [v1]
      have v2 : A.indicator (x+Y-t) = 1 := hg 62 (by decide)
      rw [w0,w1,v2] at h
      linarith only [h]

set_option linter.unusedVariables false in
private theorem alt1row1
    (e0 : x+n ≠ X+y)
    (e1 : x+r ≠ X+y)
    (e2 : x+t ≠ X+y)
    (e3 : x+r ≠ X+n)
    (e4 : x+t ≠ X+n)
    (e5 : x+Y ≠ X+n)
    (e6 : x+t ≠ X+r)
    (e7 : x+Y ≠ X+r)
    (e8 : x+Y ≠ X+t)
    (hh : someCase (flags A B x X y n r t Y) [[18, 20, 23, 27], [18, 21, 22, 27], [19, 20, 22, 27]]) : rowSet A B x n (B.light.erase y) 2 := by
  have lxX := s.xX
  have lyn := s.yn
  have lnr := s.nr
  have lrt := s.rt
  have ltY := s.tY
  have spans := s.spans
  have nxY := s.yn.trans (s.nr.trans (s.rt.trans s.tY))
  have h := s.equation s.hx s.hn
  rw [show x+n-x = n by omega, Die.coeff_light s.hn] at h
  rw [s.unif.swap.coeff (x+n-X) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at h
  rw [s.a0 _ s.hn] at h
  rw [show x+n-n = x by omega,Die.indicator_light s.hx] at h
  obtain ⟨vs,hv,hg⟩ := hh
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl
  · refine ⟨{r,t},?_,?_,?_⟩
    · intro a ha
      simp only [s.bl,mem_insert,mem_singleton,mem_erase] at ha ⊢
      omega
    · rw [card_insert_of_notMem (by simp only [mem_singleton];omega),card_singleton]
    · rw [sum_insert (by simp only [mem_singleton];omega),sum_singleton]
      have v0 : A.indicator (x+n-r) = 1 := hg 18 (by decide)
      have v1 : A.indicator (x+n-t) = 1 := hg 20 (by decide)
      have v2 : 1 - A.indicator (x+n-Y) = 1 := hg 23 (by decide)
      have w2 : A.indicator (x+n-Y) = 0 := by linarith only [v2]
      have v3 : 1 - B.indicator (x+n-X) = 1 := hg 27 (by decide)
      have w3 : B.indicator (x+n-X) = 0 := by linarith only [v3]
      rw [v0,v1,w2,w3] at h
      linarith only [h]

  · refine ⟨{r,Y},?_,?_,?_⟩
    · intro a ha
      simp only [s.bl,mem_insert,mem_singleton,mem_erase] at ha ⊢
      omega
    · rw [card_insert_of_notMem (by simp only [mem_singleton];omega),card_singleton]
    · rw [sum_insert (by simp only [mem_singleton];omega),sum_singleton]
      have v0 : A.indicator (x+n-r) = 1 := hg 18 (by decide)
      have v1 : 1 - A.indicator (x+n-t) = 1 := hg 21 (by decide)
      have w1 : A.indicator (x+n-t) = 0 := by linarith only [v1]
      have v2 : A.indicator (x+n-Y) = 1 := hg 22 (by decide)
      have v3 : 1 - B.indicator (x+n-X) = 1 := hg 27 (by decide)
      have w3 : B.indicator (x+n-X) = 0 := by linarith only [v3]
      rw [v0,w1,v2,w3] at h
      linarith only [h]

  · refine ⟨{t,Y},?_,?_,?_⟩
    · intro a ha
      simp only [s.bl,mem_insert,mem_singleton,mem_erase] at ha ⊢
      omega
    · rw [card_insert_of_notMem (by simp only [mem_singleton];omega),card_singleton]
    · rw [sum_insert (by simp only [mem_singleton];omega),sum_singleton]
      have v0 : 1 - A.indicator (x+n-r) = 1 := hg 19 (by decide)
      have w0 : A.indicator (x+n-r) = 0 := by linarith only [v0]
      have v1 : A.indicator (x+n-t) = 1 := hg 20 (by decide)
      have v2 : A.indicator (x+n-Y) = 1 := hg 22 (by decide)
      have v3 : 1 - B.indicator (x+n-X) = 1 := hg 27 (by decide)
      have w3 : B.indicator (x+n-X) = 0 := by linarith only [v3]
      rw [w0,v1,v2,w3] at h
      linarith only [h]

set_option linter.unusedVariables false in
private theorem alt1row2
    (e0 : x+n ≠ X+y)
    (e1 : x+r ≠ X+y)
    (e2 : x+t ≠ X+y)
    (e3 : x+r ≠ X+n)
    (e4 : x+t ≠ X+n)
    (e5 : x+Y ≠ X+n)
    (e6 : x+t ≠ X+r)
    (e7 : x+Y ≠ X+r)
    (e8 : x+Y ≠ X+t)
    (hh : someCase (flags A B x X y n r t Y) [[30, 34, 37, 41], [30, 35, 36, 41], [31, 34, 36, 41]]) : rowSet A B x r (B.light.erase y) 2 := by
  have lxX := s.xX
  have lyn := s.yn
  have lnr := s.nr
  have lrt := s.rt
  have ltY := s.tY
  have spans := s.spans
  have nxY := s.yn.trans (s.nr.trans (s.rt.trans s.tY))
  have h := s.equation s.hx s.hr
  rw [show x+r-x = r by omega, Die.coeff_light s.hr] at h
  rw [s.unif.swap.coeff (x+r-X) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at h
  rw [s.a0 _ s.hr] at h
  rw [show x+r-r = x by omega,Die.indicator_light s.hx] at h
  obtain ⟨vs,hv,hg⟩ := hh
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl
  · refine ⟨{n,t},?_,?_,?_⟩
    · intro a ha
      simp only [s.bl,mem_insert,mem_singleton,mem_erase] at ha ⊢
      omega
    · rw [card_insert_of_notMem (by simp only [mem_singleton];omega),card_singleton]
    · rw [sum_insert (by simp only [mem_singleton];omega),sum_singleton]
      have v0 : A.indicator (x+r-n) = 1 := hg 30 (by decide)
      have v1 : A.indicator (x+r-t) = 1 := hg 34 (by decide)
      have v2 : 1 - A.indicator (x+r-Y) = 1 := hg 37 (by decide)
      have w2 : A.indicator (x+r-Y) = 0 := by linarith only [v2]
      have v3 : 1 - B.indicator (x+r-X) = 1 := hg 41 (by decide)
      have w3 : B.indicator (x+r-X) = 0 := by linarith only [v3]
      rw [v0,v1,w2,w3] at h
      linarith only [h]

  · refine ⟨{n,Y},?_,?_,?_⟩
    · intro a ha
      simp only [s.bl,mem_insert,mem_singleton,mem_erase] at ha ⊢
      omega
    · rw [card_insert_of_notMem (by simp only [mem_singleton];omega),card_singleton]
    · rw [sum_insert (by simp only [mem_singleton];omega),sum_singleton]
      have v0 : A.indicator (x+r-n) = 1 := hg 30 (by decide)
      have v1 : 1 - A.indicator (x+r-t) = 1 := hg 35 (by decide)
      have w1 : A.indicator (x+r-t) = 0 := by linarith only [v1]
      have v2 : A.indicator (x+r-Y) = 1 := hg 36 (by decide)
      have v3 : 1 - B.indicator (x+r-X) = 1 := hg 41 (by decide)
      have w3 : B.indicator (x+r-X) = 0 := by linarith only [v3]
      rw [v0,w1,v2,w3] at h
      linarith only [h]

  · refine ⟨{t,Y},?_,?_,?_⟩
    · intro a ha
      simp only [s.bl,mem_insert,mem_singleton,mem_erase] at ha ⊢
      omega
    · rw [card_insert_of_notMem (by simp only [mem_singleton];omega),card_singleton]
    · rw [sum_insert (by simp only [mem_singleton];omega),sum_singleton]
      have v0 : 1 - A.indicator (x+r-n) = 1 := hg 31 (by decide)
      have w0 : A.indicator (x+r-n) = 0 := by linarith only [v0]
      have v1 : A.indicator (x+r-t) = 1 := hg 34 (by decide)
      have v2 : A.indicator (x+r-Y) = 1 := hg 36 (by decide)
      have v3 : 1 - B.indicator (x+r-X) = 1 := hg 41 (by decide)
      have w3 : B.indicator (x+r-X) = 0 := by linarith only [v3]
      rw [w0,v1,v2,w3] at h
      linarith only [h]

set_option linter.unusedVariables false in
private theorem alt1row3
    (e0 : x+n ≠ X+y)
    (e1 : x+r ≠ X+y)
    (e2 : x+t ≠ X+y)
    (e3 : x+r ≠ X+n)
    (e4 : x+t ≠ X+n)
    (e5 : x+Y ≠ X+n)
    (e6 : x+t ≠ X+r)
    (e7 : x+Y ≠ X+r)
    (e8 : x+Y ≠ X+t)
    (hh : someCase (flags A B x X y n r t Y) [[44, 46, 51, 55], [44, 47, 50, 55], [45, 46, 50, 55]]) : rowSet A B x t (B.light.erase y) 2 := by
  have lxX := s.xX
  have lyn := s.yn
  have lnr := s.nr
  have lrt := s.rt
  have ltY := s.tY
  have spans := s.spans
  have nxY := s.yn.trans (s.nr.trans (s.rt.trans s.tY))
  have h := s.equation s.hx s.ht
  rw [show x+t-x = t by omega, Die.coeff_light s.ht] at h
  rw [s.unif.swap.coeff (x+t-X) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at h
  rw [s.a0 _ s.ht] at h
  rw [show x+t-t = x by omega,Die.indicator_light s.hx] at h
  obtain ⟨vs,hv,hg⟩ := hh
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl
  · refine ⟨{n,r},?_,?_,?_⟩
    · intro a ha
      simp only [s.bl,mem_insert,mem_singleton,mem_erase] at ha ⊢
      omega
    · rw [card_insert_of_notMem (by simp only [mem_singleton];omega),card_singleton]
    · rw [sum_insert (by simp only [mem_singleton];omega),sum_singleton]
      have v0 : A.indicator (x+t-n) = 1 := hg 44 (by decide)
      have v1 : A.indicator (x+t-r) = 1 := hg 46 (by decide)
      have v2 : 1 - A.indicator (x+t-Y) = 1 := hg 51 (by decide)
      have w2 : A.indicator (x+t-Y) = 0 := by linarith only [v2]
      have v3 : 1 - B.indicator (x+t-X) = 1 := hg 55 (by decide)
      have w3 : B.indicator (x+t-X) = 0 := by linarith only [v3]
      rw [v0,v1,w2,w3] at h
      linarith only [h]

  · refine ⟨{n,Y},?_,?_,?_⟩
    · intro a ha
      simp only [s.bl,mem_insert,mem_singleton,mem_erase] at ha ⊢
      omega
    · rw [card_insert_of_notMem (by simp only [mem_singleton];omega),card_singleton]
    · rw [sum_insert (by simp only [mem_singleton];omega),sum_singleton]
      have v0 : A.indicator (x+t-n) = 1 := hg 44 (by decide)
      have v1 : 1 - A.indicator (x+t-r) = 1 := hg 47 (by decide)
      have w1 : A.indicator (x+t-r) = 0 := by linarith only [v1]
      have v2 : A.indicator (x+t-Y) = 1 := hg 50 (by decide)
      have v3 : 1 - B.indicator (x+t-X) = 1 := hg 55 (by decide)
      have w3 : B.indicator (x+t-X) = 0 := by linarith only [v3]
      rw [v0,w1,v2,w3] at h
      linarith only [h]

  · refine ⟨{r,Y},?_,?_,?_⟩
    · intro a ha
      simp only [s.bl,mem_insert,mem_singleton,mem_erase] at ha ⊢
      omega
    · rw [card_insert_of_notMem (by simp only [mem_singleton];omega),card_singleton]
    · rw [sum_insert (by simp only [mem_singleton];omega),sum_singleton]
      have v0 : 1 - A.indicator (x+t-n) = 1 := hg 45 (by decide)
      have w0 : A.indicator (x+t-n) = 0 := by linarith only [v0]
      have v1 : A.indicator (x+t-r) = 1 := hg 46 (by decide)
      have v2 : A.indicator (x+t-Y) = 1 := hg 50 (by decide)
      have v3 : 1 - B.indicator (x+t-X) = 1 := hg 55 (by decide)
      have w3 : B.indicator (x+t-X) = 0 := by linarith only [v3]
      rw [w0,v1,v2,w3] at h
      linarith only [h]

set_option linter.unusedVariables false in
private theorem alt1row4
    (e0 : x+n ≠ X+y)
    (e1 : x+r ≠ X+y)
    (e2 : x+t ≠ X+y)
    (e3 : x+r ≠ X+n)
    (e4 : x+t ≠ X+n)
    (e5 : x+Y ≠ X+n)
    (e6 : x+t ≠ X+r)
    (e7 : x+Y ≠ X+r)
    (e8 : x+Y ≠ X+t)
    (hh : someCase (flags A B x X y n r t Y) [[58, 60, 63], [58, 61, 62], [59, 60, 62]]) : rowSet A B x Y (B.light.erase y) 2 := by
  have lxX := s.xX
  have lyn := s.yn
  have lnr := s.nr
  have lrt := s.rt
  have ltY := s.tY
  have spans := s.spans
  have nxY := s.yn.trans (s.nr.trans (s.rt.trans s.tY))
  have h := s.equation s.hx s.hY
  rw [show x+Y-x = Y by omega, Die.coeff_light s.hY] at h
  rw [s.unif.swap.coeff (x+Y-X) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at h
  rw [show x+Y-X = Y+x-X by omega,s.b1 _ s.hx] at h
  rw [s.a0 _ s.hY] at h
  rw [show x+Y-Y = x by omega,Die.indicator_light s.hx] at h
  obtain ⟨vs,hv,hg⟩ := hh
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl
  · refine ⟨{n,r},?_,?_,?_⟩
    · intro a ha
      simp only [s.bl,mem_insert,mem_singleton,mem_erase] at ha ⊢
      omega
    · rw [card_insert_of_notMem (by simp only [mem_singleton];omega),card_singleton]
    · rw [sum_insert (by simp only [mem_singleton];omega),sum_singleton]
      have v0 : A.indicator (x+Y-n) = 1 := hg 58 (by decide)
      have v1 : A.indicator (x+Y-r) = 1 := hg 60 (by decide)
      have v2 : 1 - A.indicator (x+Y-t) = 1 := hg 63 (by decide)
      have w2 : A.indicator (x+Y-t) = 0 := by linarith only [v2]
      rw [v0,v1,w2] at h
      linarith only [h]

  · refine ⟨{n,t},?_,?_,?_⟩
    · intro a ha
      simp only [s.bl,mem_insert,mem_singleton,mem_erase] at ha ⊢
      omega
    · rw [card_insert_of_notMem (by simp only [mem_singleton];omega),card_singleton]
    · rw [sum_insert (by simp only [mem_singleton];omega),sum_singleton]
      have v0 : A.indicator (x+Y-n) = 1 := hg 58 (by decide)
      have v1 : 1 - A.indicator (x+Y-r) = 1 := hg 61 (by decide)
      have w1 : A.indicator (x+Y-r) = 0 := by linarith only [v1]
      have v2 : A.indicator (x+Y-t) = 1 := hg 62 (by decide)
      rw [v0,w1,v2] at h
      linarith only [h]

  · refine ⟨{r,t},?_,?_,?_⟩
    · intro a ha
      simp only [s.bl,mem_insert,mem_singleton,mem_erase] at ha ⊢
      omega
    · rw [card_insert_of_notMem (by simp only [mem_singleton];omega),card_singleton]
    · rw [sum_insert (by simp only [mem_singleton];omega),sum_singleton]
      have v0 : 1 - A.indicator (x+Y-n) = 1 := hg 59 (by decide)
      have w0 : A.indicator (x+Y-n) = 0 := by linarith only [v0]
      have v1 : A.indicator (x+Y-r) = 1 := hg 60 (by decide)
      have v2 : A.indicator (x+Y-t) = 1 := hg 62 (by decide)
      rw [w0,v1,v2] at h
      linarith only [h]

set_option linter.unusedVariables false in
private theorem alt2row1
    (e0 : x+n ≠ X+y)
    (e1 : x+r ≠ X+y)
    (e2 : x+t ≠ X+y)
    (e3 : x+r ≠ X+n)
    (e4 : x+t ≠ X+n)
    (e5 : x+Y ≠ X+n)
    (e6 : x+t ≠ X+r)
    (e7 : x+Y ≠ X+r)
    (e8 : x+Y ≠ X+t)
    (hh : someCase (flags A B x X y n r t Y) [[18, 20, 22, 27]]) : rowSet A B x n (B.light.erase y) 3 := by
  have lxX := s.xX
  have lyn := s.yn
  have lnr := s.nr
  have lrt := s.rt
  have ltY := s.tY
  have spans := s.spans
  have nxY := s.yn.trans (s.nr.trans (s.rt.trans s.tY))
  have h := s.equation s.hx s.hn
  rw [show x+n-x = n by omega, Die.coeff_light s.hn] at h
  rw [s.unif.swap.coeff (x+n-X) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at h
  rw [s.a0 _ s.hn] at h
  rw [show x+n-n = x by omega,Die.indicator_light s.hx] at h
  obtain ⟨vs,hv,hg⟩ := hh
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl
  · refine ⟨{r,t,Y},?_,?_,?_⟩
    · intro a ha
      simp only [s.bl,mem_insert,mem_singleton,mem_erase] at ha ⊢
      omega
    · rw [card_insert_of_notMem (by simp only [mem_insert,mem_singleton];omega),card_insert_of_notMem (by simp only [mem_singleton];omega),card_singleton]
    · rw [sum_insert (by simp only [mem_insert,mem_singleton];omega),sum_insert (by simp only [mem_singleton];omega),sum_singleton]
      have v0 : A.indicator (x+n-r) = 1 := hg 18 (by decide)
      have v1 : A.indicator (x+n-t) = 1 := hg 20 (by decide)
      have v2 : A.indicator (x+n-Y) = 1 := hg 22 (by decide)
      have v3 : 1 - B.indicator (x+n-X) = 1 := hg 27 (by decide)
      have w3 : B.indicator (x+n-X) = 0 := by linarith only [v3]
      rw [v0,v1,v2,w3] at h
      linarith only [h]

set_option linter.unusedVariables false in
private theorem alt2row2
    (e0 : x+n ≠ X+y)
    (e1 : x+r ≠ X+y)
    (e2 : x+t ≠ X+y)
    (e3 : x+r ≠ X+n)
    (e4 : x+t ≠ X+n)
    (e5 : x+Y ≠ X+n)
    (e6 : x+t ≠ X+r)
    (e7 : x+Y ≠ X+r)
    (e8 : x+Y ≠ X+t)
    (hh : someCase (flags A B x X y n r t Y) [[30, 34, 36, 41]]) : rowSet A B x r (B.light.erase y) 3 := by
  have lxX := s.xX
  have lyn := s.yn
  have lnr := s.nr
  have lrt := s.rt
  have ltY := s.tY
  have spans := s.spans
  have nxY := s.yn.trans (s.nr.trans (s.rt.trans s.tY))
  have h := s.equation s.hx s.hr
  rw [show x+r-x = r by omega, Die.coeff_light s.hr] at h
  rw [s.unif.swap.coeff (x+r-X) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at h
  rw [s.a0 _ s.hr] at h
  rw [show x+r-r = x by omega,Die.indicator_light s.hx] at h
  obtain ⟨vs,hv,hg⟩ := hh
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl
  · refine ⟨{n,t,Y},?_,?_,?_⟩
    · intro a ha
      simp only [s.bl,mem_insert,mem_singleton,mem_erase] at ha ⊢
      omega
    · rw [card_insert_of_notMem (by simp only [mem_insert,mem_singleton];omega),card_insert_of_notMem (by simp only [mem_singleton];omega),card_singleton]
    · rw [sum_insert (by simp only [mem_insert,mem_singleton];omega),sum_insert (by simp only [mem_singleton];omega),sum_singleton]
      have v0 : A.indicator (x+r-n) = 1 := hg 30 (by decide)
      have v1 : A.indicator (x+r-t) = 1 := hg 34 (by decide)
      have v2 : A.indicator (x+r-Y) = 1 := hg 36 (by decide)
      have v3 : 1 - B.indicator (x+r-X) = 1 := hg 41 (by decide)
      have w3 : B.indicator (x+r-X) = 0 := by linarith only [v3]
      rw [v0,v1,v2,w3] at h
      linarith only [h]

set_option linter.unusedVariables false in
private theorem alt2row3
    (e0 : x+n ≠ X+y)
    (e1 : x+r ≠ X+y)
    (e2 : x+t ≠ X+y)
    (e3 : x+r ≠ X+n)
    (e4 : x+t ≠ X+n)
    (e5 : x+Y ≠ X+n)
    (e6 : x+t ≠ X+r)
    (e7 : x+Y ≠ X+r)
    (e8 : x+Y ≠ X+t)
    (hh : someCase (flags A B x X y n r t Y) [[44, 46, 50, 55]]) : rowSet A B x t (B.light.erase y) 3 := by
  have lxX := s.xX
  have lyn := s.yn
  have lnr := s.nr
  have lrt := s.rt
  have ltY := s.tY
  have spans := s.spans
  have nxY := s.yn.trans (s.nr.trans (s.rt.trans s.tY))
  have h := s.equation s.hx s.ht
  rw [show x+t-x = t by omega, Die.coeff_light s.ht] at h
  rw [s.unif.swap.coeff (x+t-X) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at h
  rw [s.a0 _ s.ht] at h
  rw [show x+t-t = x by omega,Die.indicator_light s.hx] at h
  obtain ⟨vs,hv,hg⟩ := hh
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl
  · refine ⟨{n,r,Y},?_,?_,?_⟩
    · intro a ha
      simp only [s.bl,mem_insert,mem_singleton,mem_erase] at ha ⊢
      omega
    · rw [card_insert_of_notMem (by simp only [mem_insert,mem_singleton];omega),card_insert_of_notMem (by simp only [mem_singleton];omega),card_singleton]
    · rw [sum_insert (by simp only [mem_insert,mem_singleton];omega),sum_insert (by simp only [mem_singleton];omega),sum_singleton]
      have v0 : A.indicator (x+t-n) = 1 := hg 44 (by decide)
      have v1 : A.indicator (x+t-r) = 1 := hg 46 (by decide)
      have v2 : A.indicator (x+t-Y) = 1 := hg 50 (by decide)
      have v3 : 1 - B.indicator (x+t-X) = 1 := hg 55 (by decide)
      have w3 : B.indicator (x+t-X) = 0 := by linarith only [v3]
      rw [v0,v1,v2,w3] at h
      linarith only [h]

set_option linter.unusedVariables false in
private theorem alt2row4
    (e0 : x+n ≠ X+y)
    (e1 : x+r ≠ X+y)
    (e2 : x+t ≠ X+y)
    (e3 : x+r ≠ X+n)
    (e4 : x+t ≠ X+n)
    (e5 : x+Y ≠ X+n)
    (e6 : x+t ≠ X+r)
    (e7 : x+Y ≠ X+r)
    (e8 : x+Y ≠ X+t)
    (hh : someCase (flags A B x X y n r t Y) [[58, 60, 62]]) : rowSet A B x Y (B.light.erase y) 3 := by
  have lxX := s.xX
  have lyn := s.yn
  have lnr := s.nr
  have lrt := s.rt
  have ltY := s.tY
  have spans := s.spans
  have nxY := s.yn.trans (s.nr.trans (s.rt.trans s.tY))
  have h := s.equation s.hx s.hY
  rw [show x+Y-x = Y by omega, Die.coeff_light s.hY] at h
  rw [s.unif.swap.coeff (x+Y-X) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at h
  rw [show x+Y-X = Y+x-X by omega,s.b1 _ s.hx] at h
  rw [s.a0 _ s.hY] at h
  rw [show x+Y-Y = x by omega,Die.indicator_light s.hx] at h
  obtain ⟨vs,hv,hg⟩ := hh
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl
  · refine ⟨{n,r,t},?_,?_,?_⟩
    · intro a ha
      simp only [s.bl,mem_insert,mem_singleton,mem_erase] at ha ⊢
      omega
    · rw [card_insert_of_notMem (by simp only [mem_insert,mem_singleton];omega),card_insert_of_notMem (by simp only [mem_singleton];omega),card_singleton]
    · rw [sum_insert (by simp only [mem_insert,mem_singleton];omega),sum_insert (by simp only [mem_singleton];omega),sum_singleton]
      have v0 : A.indicator (x+Y-n) = 1 := hg 58 (by decide)
      have v1 : A.indicator (x+Y-r) = 1 := hg 60 (by decide)
      have v2 : A.indicator (x+Y-t) = 1 := hg 62 (by decide)
      rw [v0,v1,v2] at h
      linarith only [h]

theorem pattern0
    (e0 : x+n ≠ X+y)
    (e1 : x+r ≠ X+y)
    (e2 : x+t ≠ X+y)
    (e3 : x+r ≠ X+n)
    (e4 : x+t ≠ X+n)
    (e5 : x+Y ≠ X+n)
    (e6 : x+t ≠ X+r)
    (e7 : x+Y ≠ X+r)
    (e8 : x+Y ≠ X+t)
    : ∀ p ∈ [[[[18, 21, 23, 27], [19, 20, 23, 27], [19, 21, 22, 27]], [[30, 35, 37, 41], [31, 34, 37, 41], [31, 35, 36, 41]], [[44, 47, 51, 55], [45, 46, 51, 55], [45, 47, 50, 55]], [[58, 61, 63], [59, 60, 63], [59, 61, 62]]],[[[18, 20, 23, 27], [18, 21, 22, 27], [19, 20, 22, 27]], [[30, 34, 37, 41], [30, 35, 36, 41], [31, 34, 36, 41]], [[44, 46, 51, 55], [44, 47, 50, 55], [45, 46, 50, 55]], [[58, 60, 63], [58, 61, 62], [59, 60, 62]]],[[[18, 20, 22, 27]], [[30, 34, 36, 41]], [[44, 46, 50, 55]], [[58, 60, 62]]]], Template (flags A B x X y n r t Y) p := by
  have lxX := s.xX
  have lyn := s.yn
  have lnr := s.nr
  have lrt := s.rt
  have ltY := s.tY
  have spans := s.spans
  have nxY := s.yn.trans (s.nr.trans (s.rt.trans s.tY))
  have hd := s.distinctRows e0 e1 e2 e3 e4 e5 e6 e7 e8
  intro p hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl
  · intro h
    have a1 := s.alt0row1 e0 e1 e2 e3 e4 e5 e6 e7 e8 (h [[18, 21, 23, 27], [19, 20, 23, 27], [19, 21, 22, 27]] (by decide))
    have a2 := s.alt0row2 e0 e1 e2 e3 e4 e5 e6 e7 e8 (h [[30, 35, 37, 41], [31, 34, 37, 41], [31, 35, 36, 41]] (by decide))
    have a3 := s.alt0row3 e0 e1 e2 e3 e4 e5 e6 e7 e8 (h [[44, 47, 51, 55], [45, 46, 51, 55], [45, 47, 50, 55]] (by decide))
    have a4 := s.alt0row4 e0 e1 e2 e3 e4 e5 e6 e7 e8 (h [[58, 61, 63], [59, 60, 63], [59, 61, 62]] (by decide))
    have hb : B.light.card = 5 := by
      rw [s.bl,card_insert_of_notMem (by simp only [mem_insert,mem_singleton];omega),
        card_insert_of_notMem (by simp only [mem_insert,mem_singleton];omega),
        card_insert_of_notMem (by simp only [mem_insert,mem_singleton];omega),card_pair s.tY.ne]
    apply Counts.no_strip s.unif hd s.xX.ne s.al hb s.hy
      (mem_erase.mpr ⟨nxY.ne.symm,s.hY⟩) s.left s.right (l := 1) (by decide)
    intro i hi
    simp only [mem_erase,s.bl,mem_insert,mem_singleton] at hi
    obtain ⟨hne,hi⟩ := hi
    rcases hi with rfl|rfl|rfl|rfl|rfl
    · contradiction
    · exact a1
    · exact a2
    · exact a3
    · exact a4
  · intro h
    have a1 := s.alt1row1 e0 e1 e2 e3 e4 e5 e6 e7 e8 (h [[18, 20, 23, 27], [18, 21, 22, 27], [19, 20, 22, 27]] (by decide))
    have a2 := s.alt1row2 e0 e1 e2 e3 e4 e5 e6 e7 e8 (h [[30, 34, 37, 41], [30, 35, 36, 41], [31, 34, 36, 41]] (by decide))
    have a3 := s.alt1row3 e0 e1 e2 e3 e4 e5 e6 e7 e8 (h [[44, 46, 51, 55], [44, 47, 50, 55], [45, 46, 50, 55]] (by decide))
    have a4 := s.alt1row4 e0 e1 e2 e3 e4 e5 e6 e7 e8 (h [[58, 60, 63], [58, 61, 62], [59, 60, 62]] (by decide))
    have hb : B.light.card = 5 := by
      rw [s.bl,card_insert_of_notMem (by simp only [mem_insert,mem_singleton];omega),
        card_insert_of_notMem (by simp only [mem_insert,mem_singleton];omega),
        card_insert_of_notMem (by simp only [mem_insert,mem_singleton];omega),card_pair s.tY.ne]
    apply Counts.no_strip s.unif hd s.xX.ne s.al hb s.hy
      (mem_erase.mpr ⟨nxY.ne.symm,s.hY⟩) s.left s.right (l := 2) (by decide)
    intro i hi
    simp only [mem_erase,s.bl,mem_insert,mem_singleton] at hi
    obtain ⟨hne,hi⟩ := hi
    rcases hi with rfl|rfl|rfl|rfl|rfl
    · contradiction
    · exact a1
    · exact a2
    · exact a3
    · exact a4
  · intro h
    have a1 := s.alt2row1 e0 e1 e2 e3 e4 e5 e6 e7 e8 (h [[18, 20, 22, 27]] (by decide))
    have a2 := s.alt2row2 e0 e1 e2 e3 e4 e5 e6 e7 e8 (h [[30, 34, 36, 41]] (by decide))
    have a3 := s.alt2row3 e0 e1 e2 e3 e4 e5 e6 e7 e8 (h [[44, 46, 50, 55]] (by decide))
    have a4 := s.alt2row4 e0 e1 e2 e3 e4 e5 e6 e7 e8 (h [[58, 60, 62]] (by decide))
    have hb : B.light.card = 5 := by
      rw [s.bl,card_insert_of_notMem (by simp only [mem_insert,mem_singleton];omega),
        card_insert_of_notMem (by simp only [mem_insert,mem_singleton];omega),
        card_insert_of_notMem (by simp only [mem_insert,mem_singleton];omega),card_pair s.tY.ne]
    apply Counts.no_strip s.unif hd s.xX.ne s.al hb s.hy
      (mem_erase.mpr ⟨nxY.ne.symm,s.hY⟩) s.left s.right (l := 3) (by decide)
    intro i hi
    simp only [mem_erase,s.bl,mem_insert,mem_singleton] at hi
    obtain ⟨hne,hi⟩ := hi
    rcases hi with rfl|rfl|rfl|rfl|rfl
    · contradiction
    · exact a1
    · exact a2
    · exact a3
    · exact a4

end TwoFive
end Letac.Wide
