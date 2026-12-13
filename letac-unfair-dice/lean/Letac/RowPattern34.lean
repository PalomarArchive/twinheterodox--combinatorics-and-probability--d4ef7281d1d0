module

public import Letac.FourRows
public import Letac.ShiftProof

@[expose] public section
noncomputable section
namespace Letac.Wide
open Finset Grid

namespace ThreeFour
variable {A B : Die} {x m X y n r Y : ℤ} (s : ThreeFour A B x m X y n r Y)
include s

set_option maxHeartbeats 12000000
set_option maxRecDepth 4096


set_option linter.unusedVariables false in
private theorem distinctRows
    (e0 : x+n ≠ m+y)
    (e1 : x+r ≠ m+y)
    (e2 : x+Y ≠ m+y)
    (e3 : x+r ≠ m+n)
    (e4 : x+Y ≠ m+n)
    (e5 : x+Y ≠ m+r)
    (e6 : x+n ≠ X+y)
    (e7 : x+r ≠ X+y)
    (e8 : x+r ≠ X+n)
    (e9 : x+Y ≠ X+n)
    (e10 : x+Y ≠ X+r)
    (e11 : m+n ≠ X+y)
    (e12 : m+r ≠ X+y)
    (e13 : m+Y ≠ X+y)
    (e14 : m+r ≠ X+n)
    (e15 : m+Y ≠ X+n)
    (e16 : m+Y ≠ X+r)
    : distinctTotals A.light B.light := by
  have lxm := s.xm
  have lmX := s.mX
  have lyn := s.yn
  have lnr := s.nr
  have lrY := s.rY
  have spans := s.spans
  rintro ⟨u,v⟩ hu ⟨w,z⟩ hw eq
  simp only [mem_coe,mem_product,s.al,s.bl,mem_insert,mem_singleton] at hu hw
  change u+v=w+z at eq
  apply Prod.ext <;> dsimp only <;> omega

set_option linter.unusedVariables false in
private theorem alt0row0
    (e0 : x+n ≠ m+y)
    (e1 : x+r ≠ m+y)
    (e2 : x+Y ≠ m+y)
    (e3 : x+r ≠ m+n)
    (e4 : x+Y ≠ m+n)
    (e5 : x+Y ≠ m+r)
    (e6 : x+n ≠ X+y)
    (e7 : x+r ≠ X+y)
    (e8 : x+r ≠ X+n)
    (e9 : x+Y ≠ X+n)
    (e10 : x+Y ≠ X+r)
    (e11 : m+n ≠ X+y)
    (e12 : m+r ≠ X+y)
    (e13 : m+Y ≠ X+y)
    (e14 : m+r ≠ X+n)
    (e15 : m+Y ≠ X+n)
    (e16 : m+Y ≠ X+r)
    (hh : someCase (flags A B x m X y n r Y) [[2, 4, 7, 11, 13], [2, 5, 6, 11, 13], [3, 4, 6, 11, 13]]) : rowSet A B x y B.light 2 := by
  have lxm := s.xm
  have lmX := s.mX
  have lyn := s.yn
  have lnr := s.nr
  have lrY := s.rY
  have spans := s.spans
  have h := s.equation s.hx s.hy
  rw [show x+y-x = y by omega, Die.coeff_light s.hy] at h
  rw [s.unif.swap.coeff (x+y-m) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at h
  rw [s.unif.swap.coeff (x+y-X) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at h
  rw [show x+y-y = x by omega,Die.indicator_light s.hx] at h
  obtain ⟨vs,hv,hg⟩ := hh
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl
  · refine ⟨{n,r},?_,?_,?_⟩
    · intro a ha
      simp only [s.bl,mem_insert,mem_singleton,mem_erase] at ha ⊢
      omega
    · rw [card_insert_of_notMem (by simp only [mem_singleton];omega),card_singleton]
    · rw [sum_insert (by simp only [mem_singleton];omega),sum_singleton]
      have v0 : A.indicator (x+y-n) = 1 := hg 2 (by decide)
      have v1 : A.indicator (x+y-r) = 1 := hg 4 (by decide)
      have v2 : 1 - A.indicator (x+y-Y) = 1 := hg 7 (by decide)
      have w2 : A.indicator (x+y-Y) = 0 := by linarith only [v2]
      have v3 : 1 - B.indicator (x+y-m) = 1 := hg 11 (by decide)
      have w3 : B.indicator (x+y-m) = 0 := by linarith only [v3]
      have v4 : 1 - B.indicator (x+y-X) = 1 := hg 13 (by decide)
      have w4 : B.indicator (x+y-X) = 0 := by linarith only [v4]
      rw [v0,v1,w2,w3,w4] at h
      linarith only [h]

  · refine ⟨{n,Y},?_,?_,?_⟩
    · intro a ha
      simp only [s.bl,mem_insert,mem_singleton,mem_erase] at ha ⊢
      omega
    · rw [card_insert_of_notMem (by simp only [mem_singleton];omega),card_singleton]
    · rw [sum_insert (by simp only [mem_singleton];omega),sum_singleton]
      have v0 : A.indicator (x+y-n) = 1 := hg 2 (by decide)
      have v1 : 1 - A.indicator (x+y-r) = 1 := hg 5 (by decide)
      have w1 : A.indicator (x+y-r) = 0 := by linarith only [v1]
      have v2 : A.indicator (x+y-Y) = 1 := hg 6 (by decide)
      have v3 : 1 - B.indicator (x+y-m) = 1 := hg 11 (by decide)
      have w3 : B.indicator (x+y-m) = 0 := by linarith only [v3]
      have v4 : 1 - B.indicator (x+y-X) = 1 := hg 13 (by decide)
      have w4 : B.indicator (x+y-X) = 0 := by linarith only [v4]
      rw [v0,w1,v2,w3,w4] at h
      linarith only [h]

  · refine ⟨{r,Y},?_,?_,?_⟩
    · intro a ha
      simp only [s.bl,mem_insert,mem_singleton,mem_erase] at ha ⊢
      omega
    · rw [card_insert_of_notMem (by simp only [mem_singleton];omega),card_singleton]
    · rw [sum_insert (by simp only [mem_singleton];omega),sum_singleton]
      have v0 : 1 - A.indicator (x+y-n) = 1 := hg 3 (by decide)
      have w0 : A.indicator (x+y-n) = 0 := by linarith only [v0]
      have v1 : A.indicator (x+y-r) = 1 := hg 4 (by decide)
      have v2 : A.indicator (x+y-Y) = 1 := hg 6 (by decide)
      have v3 : 1 - B.indicator (x+y-m) = 1 := hg 11 (by decide)
      have w3 : B.indicator (x+y-m) = 0 := by linarith only [v3]
      have v4 : 1 - B.indicator (x+y-X) = 1 := hg 13 (by decide)
      have w4 : B.indicator (x+y-X) = 0 := by linarith only [v4]
      rw [w0,v1,v2,w3,w4] at h
      linarith only [h]

set_option linter.unusedVariables false in
private theorem alt0row1
    (e0 : x+n ≠ m+y)
    (e1 : x+r ≠ m+y)
    (e2 : x+Y ≠ m+y)
    (e3 : x+r ≠ m+n)
    (e4 : x+Y ≠ m+n)
    (e5 : x+Y ≠ m+r)
    (e6 : x+n ≠ X+y)
    (e7 : x+r ≠ X+y)
    (e8 : x+r ≠ X+n)
    (e9 : x+Y ≠ X+n)
    (e10 : x+Y ≠ X+r)
    (e11 : m+n ≠ X+y)
    (e12 : m+r ≠ X+y)
    (e13 : m+Y ≠ X+y)
    (e14 : m+r ≠ X+n)
    (e15 : m+Y ≠ X+n)
    (e16 : m+Y ≠ X+r)
    (hh : someCase (flags A B x m X y n r Y) [[18, 20, 25, 27]]) : rowSet A B x n B.light 2 := by
  have lxm := s.xm
  have lmX := s.mX
  have lyn := s.yn
  have lnr := s.nr
  have lrY := s.rY
  have spans := s.spans
  have h := s.equation s.hx s.hn
  rw [show x+n-x = n by omega, Die.coeff_light s.hn] at h
  rw [s.unif.swap.coeff (x+n-m) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at h
  rw [s.unif.swap.coeff (x+n-X) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at h
  rw [s.a0 _ s.hn] at h
  rw [show x+n-n = x by omega,Die.indicator_light s.hx] at h
  obtain ⟨vs,hv,hg⟩ := hh
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl
  · refine ⟨{r,Y},?_,?_,?_⟩
    · intro a ha
      simp only [s.bl,mem_insert,mem_singleton,mem_erase] at ha ⊢
      omega
    · rw [card_insert_of_notMem (by simp only [mem_singleton];omega),card_singleton]
    · rw [sum_insert (by simp only [mem_singleton];omega),sum_singleton]
      have v0 : A.indicator (x+n-r) = 1 := hg 18 (by decide)
      have v1 : A.indicator (x+n-Y) = 1 := hg 20 (by decide)
      have v2 : 1 - B.indicator (x+n-m) = 1 := hg 25 (by decide)
      have w2 : B.indicator (x+n-m) = 0 := by linarith only [v2]
      have v3 : 1 - B.indicator (x+n-X) = 1 := hg 27 (by decide)
      have w3 : B.indicator (x+n-X) = 0 := by linarith only [v3]
      rw [v0,v1,w2,w3] at h
      linarith only [h]

set_option linter.unusedVariables false in
private theorem alt0row2
    (e0 : x+n ≠ m+y)
    (e1 : x+r ≠ m+y)
    (e2 : x+Y ≠ m+y)
    (e3 : x+r ≠ m+n)
    (e4 : x+Y ≠ m+n)
    (e5 : x+Y ≠ m+r)
    (e6 : x+n ≠ X+y)
    (e7 : x+r ≠ X+y)
    (e8 : x+r ≠ X+n)
    (e9 : x+Y ≠ X+n)
    (e10 : x+Y ≠ X+r)
    (e11 : m+n ≠ X+y)
    (e12 : m+r ≠ X+y)
    (e13 : m+Y ≠ X+y)
    (e14 : m+r ≠ X+n)
    (e15 : m+Y ≠ X+n)
    (e16 : m+Y ≠ X+r)
    (hh : someCase (flags A B x m X y n r Y) [[30, 34, 39, 41]]) : rowSet A B x r B.light 2 := by
  have lxm := s.xm
  have lmX := s.mX
  have lyn := s.yn
  have lnr := s.nr
  have lrY := s.rY
  have spans := s.spans
  have h := s.equation s.hx s.hr
  rw [show x+r-x = r by omega, Die.coeff_light s.hr] at h
  rw [s.unif.swap.coeff (x+r-m) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at h
  rw [s.unif.swap.coeff (x+r-X) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at h
  rw [s.a0 _ s.hr] at h
  rw [show x+r-r = x by omega,Die.indicator_light s.hx] at h
  obtain ⟨vs,hv,hg⟩ := hh
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl
  · refine ⟨{n,Y},?_,?_,?_⟩
    · intro a ha
      simp only [s.bl,mem_insert,mem_singleton,mem_erase] at ha ⊢
      omega
    · rw [card_insert_of_notMem (by simp only [mem_singleton];omega),card_singleton]
    · rw [sum_insert (by simp only [mem_singleton];omega),sum_singleton]
      have v0 : A.indicator (x+r-n) = 1 := hg 30 (by decide)
      have v1 : A.indicator (x+r-Y) = 1 := hg 34 (by decide)
      have v2 : 1 - B.indicator (x+r-m) = 1 := hg 39 (by decide)
      have w2 : B.indicator (x+r-m) = 0 := by linarith only [v2]
      have v3 : 1 - B.indicator (x+r-X) = 1 := hg 41 (by decide)
      have w3 : B.indicator (x+r-X) = 0 := by linarith only [v3]
      rw [v0,v1,w2,w3] at h
      linarith only [h]

set_option linter.unusedVariables false in
private theorem alt0row3
    (e0 : x+n ≠ m+y)
    (e1 : x+r ≠ m+y)
    (e2 : x+Y ≠ m+y)
    (e3 : x+r ≠ m+n)
    (e4 : x+Y ≠ m+n)
    (e5 : x+Y ≠ m+r)
    (e6 : x+n ≠ X+y)
    (e7 : x+r ≠ X+y)
    (e8 : x+r ≠ X+n)
    (e9 : x+Y ≠ X+n)
    (e10 : x+Y ≠ X+r)
    (e11 : m+n ≠ X+y)
    (e12 : m+r ≠ X+y)
    (e13 : m+Y ≠ X+y)
    (e14 : m+r ≠ X+n)
    (e15 : m+Y ≠ X+n)
    (e16 : m+Y ≠ X+r)
    (hh : someCase (flags A B x m X y n r Y) [[44, 46, 53]]) : rowSet A B x Y B.light 2 := by
  have lxm := s.xm
  have lmX := s.mX
  have lyn := s.yn
  have lnr := s.nr
  have lrY := s.rY
  have spans := s.spans
  have h := s.equation s.hx s.hY
  rw [show x+Y-x = Y by omega, Die.coeff_light s.hY] at h
  rw [s.unif.swap.coeff (x+Y-m) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at h
  rw [s.unif.swap.coeff (x+Y-X) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at h
  rw [show x+Y-X = Y+x-X by omega,s.b1 _ s.hx] at h
  rw [s.a0 _ s.hY] at h
  rw [show x+Y-Y = x by omega,Die.indicator_light s.hx] at h
  obtain ⟨vs,hv,hg⟩ := hh
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl
  · refine ⟨{n,r},?_,?_,?_⟩
    · intro a ha
      simp only [s.bl,mem_insert,mem_singleton,mem_erase] at ha ⊢
      omega
    · rw [card_insert_of_notMem (by simp only [mem_singleton];omega),card_singleton]
    · rw [sum_insert (by simp only [mem_singleton];omega),sum_singleton]
      have v0 : A.indicator (x+Y-n) = 1 := hg 44 (by decide)
      have v1 : A.indicator (x+Y-r) = 1 := hg 46 (by decide)
      have v2 : 1 - B.indicator (x+Y-m) = 1 := hg 53 (by decide)
      have w2 : B.indicator (x+Y-m) = 0 := by linarith only [v2]
      rw [v0,v1,w2] at h
      linarith only [h]

set_option linter.unusedVariables false in
private theorem alt0row4
    (e0 : x+n ≠ m+y)
    (e1 : x+r ≠ m+y)
    (e2 : x+Y ≠ m+y)
    (e3 : x+r ≠ m+n)
    (e4 : x+Y ≠ m+n)
    (e5 : x+Y ≠ m+r)
    (e6 : x+n ≠ X+y)
    (e7 : x+r ≠ X+y)
    (e8 : x+r ≠ X+n)
    (e9 : x+Y ≠ X+n)
    (e10 : x+Y ≠ X+r)
    (e11 : m+n ≠ X+y)
    (e12 : m+r ≠ X+y)
    (e13 : m+Y ≠ X+y)
    (e14 : m+r ≠ X+n)
    (e15 : m+Y ≠ X+n)
    (e16 : m+Y ≠ X+r)
    (hh : someCase (flags A B x m X y n r Y) [[58, 60, 63, 69], [58, 61, 62, 69], [59, 60, 62, 69]]) : rowSet A B m y B.light 2 := by
  have lxm := s.xm
  have lmX := s.mX
  have lyn := s.yn
  have lnr := s.nr
  have lrY := s.rY
  have spans := s.spans
  have h := s.equation s.hm s.hy
  rw [s.unif.swap.coeff (m+y-x) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at h
  rw [show m+y-x = y+m-x by omega,s.b0 _ s.hm] at h
  rw [show m+y-m = y by omega, Die.coeff_light s.hy] at h
  rw [s.unif.swap.coeff (m+y-X) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at h
  rw [show m+y-y = m by omega,Die.indicator_light s.hm] at h
  obtain ⟨vs,hv,hg⟩ := hh
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl
  · refine ⟨{n,r},?_,?_,?_⟩
    · intro a ha
      simp only [s.bl,mem_insert,mem_singleton,mem_erase] at ha ⊢
      omega
    · rw [card_insert_of_notMem (by simp only [mem_singleton];omega),card_singleton]
    · rw [sum_insert (by simp only [mem_singleton];omega),sum_singleton]
      have v0 : A.indicator (m+y-n) = 1 := hg 58 (by decide)
      have v1 : A.indicator (m+y-r) = 1 := hg 60 (by decide)
      have v2 : 1 - A.indicator (m+y-Y) = 1 := hg 63 (by decide)
      have w2 : A.indicator (m+y-Y) = 0 := by linarith only [v2]
      have v3 : 1 - B.indicator (m+y-X) = 1 := hg 69 (by decide)
      have w3 : B.indicator (m+y-X) = 0 := by linarith only [v3]
      rw [v0,v1,w2,w3] at h
      linarith only [h]

  · refine ⟨{n,Y},?_,?_,?_⟩
    · intro a ha
      simp only [s.bl,mem_insert,mem_singleton,mem_erase] at ha ⊢
      omega
    · rw [card_insert_of_notMem (by simp only [mem_singleton];omega),card_singleton]
    · rw [sum_insert (by simp only [mem_singleton];omega),sum_singleton]
      have v0 : A.indicator (m+y-n) = 1 := hg 58 (by decide)
      have v1 : 1 - A.indicator (m+y-r) = 1 := hg 61 (by decide)
      have w1 : A.indicator (m+y-r) = 0 := by linarith only [v1]
      have v2 : A.indicator (m+y-Y) = 1 := hg 62 (by decide)
      have v3 : 1 - B.indicator (m+y-X) = 1 := hg 69 (by decide)
      have w3 : B.indicator (m+y-X) = 0 := by linarith only [v3]
      rw [v0,w1,v2,w3] at h
      linarith only [h]

  · refine ⟨{r,Y},?_,?_,?_⟩
    · intro a ha
      simp only [s.bl,mem_insert,mem_singleton,mem_erase] at ha ⊢
      omega
    · rw [card_insert_of_notMem (by simp only [mem_singleton];omega),card_singleton]
    · rw [sum_insert (by simp only [mem_singleton];omega),sum_singleton]
      have v0 : 1 - A.indicator (m+y-n) = 1 := hg 59 (by decide)
      have w0 : A.indicator (m+y-n) = 0 := by linarith only [v0]
      have v1 : A.indicator (m+y-r) = 1 := hg 60 (by decide)
      have v2 : A.indicator (m+y-Y) = 1 := hg 62 (by decide)
      have v3 : 1 - B.indicator (m+y-X) = 1 := hg 69 (by decide)
      have w3 : B.indicator (m+y-X) = 0 := by linarith only [v3]
      rw [w0,v1,v2,w3] at h
      linarith only [h]

set_option linter.unusedVariables false in
private theorem alt0row8
    (e0 : x+n ≠ m+y)
    (e1 : x+r ≠ m+y)
    (e2 : x+Y ≠ m+y)
    (e3 : x+r ≠ m+n)
    (e4 : x+Y ≠ m+n)
    (e5 : x+Y ≠ m+r)
    (e6 : x+n ≠ X+y)
    (e7 : x+r ≠ X+y)
    (e8 : x+r ≠ X+n)
    (e9 : x+Y ≠ X+n)
    (e10 : x+Y ≠ X+r)
    (e11 : m+n ≠ X+y)
    (e12 : m+r ≠ X+y)
    (e13 : m+Y ≠ X+y)
    (e14 : m+r ≠ X+n)
    (e15 : m+Y ≠ X+n)
    (e16 : m+Y ≠ X+r)
    (hh : someCase (flags A B x m X y n r Y) [[114, 116, 123]]) : rowSet A B X y B.light 2 := by
  have lxm := s.xm
  have lmX := s.mX
  have lyn := s.yn
  have lnr := s.nr
  have lrY := s.rY
  have spans := s.spans
  have h := s.equation s.hX s.hy
  rw [s.unif.swap.coeff (X+y-x) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at h
  rw [show X+y-x = y+X-x by omega,s.b0 _ s.hX] at h
  rw [s.unif.swap.coeff (X+y-m) (by rw [s.bl];simp only [mem_insert,mem_singleton];omega)] at h
  rw [show X+y-X = y by omega, Die.coeff_light s.hy] at h
  rw [show X+y-y = X by omega,Die.indicator_light s.hX] at h
  rw [s.a1 _ s.hy] at h
  obtain ⟨vs,hv,hg⟩ := hh
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl
  · refine ⟨{n,r},?_,?_,?_⟩
    · intro a ha
      simp only [s.bl,mem_insert,mem_singleton,mem_erase] at ha ⊢
      omega
    · rw [card_insert_of_notMem (by simp only [mem_singleton];omega),card_singleton]
    · rw [sum_insert (by simp only [mem_singleton];omega),sum_singleton]
      have v0 : A.indicator (X+y-n) = 1 := hg 114 (by decide)
      have v1 : A.indicator (X+y-r) = 1 := hg 116 (by decide)
      have v2 : 1 - B.indicator (X+y-m) = 1 := hg 123 (by decide)
      have w2 : B.indicator (X+y-m) = 0 := by linarith only [v2]
      rw [v0,v1,w2] at h
      linarith only [h]

theorem pattern0
    (e0 : x+n ≠ m+y)
    (e1 : x+r ≠ m+y)
    (e2 : x+Y ≠ m+y)
    (e3 : x+r ≠ m+n)
    (e4 : x+Y ≠ m+n)
    (e5 : x+Y ≠ m+r)
    (e6 : x+n ≠ X+y)
    (e7 : x+r ≠ X+y)
    (e8 : x+r ≠ X+n)
    (e9 : x+Y ≠ X+n)
    (e10 : x+Y ≠ X+r)
    (e11 : m+n ≠ X+y)
    (e12 : m+r ≠ X+y)
    (e13 : m+Y ≠ X+y)
    (e14 : m+r ≠ X+n)
    (e15 : m+Y ≠ X+n)
    (e16 : m+Y ≠ X+r)
    : ∀ p ∈ [[[[2, 4, 7, 11, 13], [2, 5, 6, 11, 13], [3, 4, 6, 11, 13]], [[18, 20, 25, 27]], [[30, 34, 39, 41]], [[44, 46, 53]], [[58, 60, 63, 69], [58, 61, 62, 69], [59, 60, 62, 69]], [[114, 116, 123]]]], Template (flags A B x m X y n r Y) p := by
  have lxm := s.xm
  have lmX := s.mX
  have lyn := s.yn
  have lnr := s.nr
  have lrY := s.rY
  have spans := s.spans
  have hd := s.distinctRows e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16
  intro p hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl
  · intro h
    have a0 := s.alt0row0 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 (h [[2, 4, 7, 11, 13], [2, 5, 6, 11, 13], [3, 4, 6, 11, 13]] (by decide))
    have a1 := s.alt0row1 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 (h [[18, 20, 25, 27]] (by decide))
    have a2 := s.alt0row2 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 (h [[30, 34, 39, 41]] (by decide))
    have a3 := s.alt0row3 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 (h [[44, 46, 53]] (by decide))
    have a4 := s.alt0row4 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 (h [[58, 60, 63, 69], [58, 61, 62, 69], [59, 60, 62, 69]] (by decide))
    have a8 := s.alt0row8 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 (h [[114, 116, 123]] (by decide))
    apply s.constant_rows hd _ a4 a8
    intro i hi
    simp only [s.bl,mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl
    · exact a0
    · exact a1
    · exact a2
    · exact a3

end ThreeFour
end Letac.Wide
