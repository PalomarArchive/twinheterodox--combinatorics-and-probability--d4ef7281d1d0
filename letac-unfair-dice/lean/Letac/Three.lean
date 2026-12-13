module

public import Letac.GridTree
public import Letac.TwoThree

@[expose] public section
noncomputable section
namespace Letac.Grid
open Finset

structure Three (A B : Die) (x m X y n Y : ℤ) : Prop where
  unif : uniform A B
  xm : x < m
  mX : m < X
  yn : y < n
  nY : n < Y
  al : A.light = {x,m,X}
  bl : B.light = {y,n,Y}
  spans : X-x < Y-y
  left : A.weight x + B.weight y = 1
  right : A.weight X + B.weight Y = 1
  a0 : ∀ v ∈ B.light, A.indicator (x+v-y) = 0
  a1 : ∀ v ∈ B.light, A.indicator (X+v-Y) = 0
  b0 : ∀ u ∈ A.light, B.indicator (y+u-x) = 0
  b1 : ∀ u ∈ A.light, B.indicator (Y+u-X) = 0

theorem middle {A : Die} (hA : A.light.Nonempty) (ha : A.light.card = 3) :
    ∃ m, A.light.min' hA < m ∧ m < A.light.max' hA ∧
      A.light = {A.light.min' hA,m,A.light.max' hA} := by
  have := inside_size hA (by omega)
  obtain ⟨m,hm⟩ := card_eq_one.mp (show (inside A hA).card = 1 by omega)
  obtain ⟨hmX,hm'⟩ := mem_erase.mp (show m ∈ inside A hA by simp [hm])
  obtain ⟨hmx,hmA⟩ := mem_erase.mp hm'
  have l := lt_of_le_of_ne (A.light.min'_le _ hmA) hmx.symm
  have u := lt_of_le_of_ne (A.light.le_max' _ hmA) hmX
  refine ⟨m,l,u,?_⟩
  symm
  exact eq_of_subset_of_card_le (insert_subset (min'_mem ..)
    (insert_subset hmA (singleton_subset_iff.mpr (max'_mem ..))))
    (by rw [card_insert_of_notMem (by simp [l.ne,(l.trans u).ne]),card_pair u.ne,ha])

theorem makeThree {A B : Die} (h : uniform A B) (ha : A.light.card = 3) (hb : B.light.card = 3)
    (hA : A.light.Nonempty) (hB : B.light.Nonempty)
    (hspan : width A.light hA < width B.light hB) :
    ∃ x m X y n Y, Three A B x m X y n Y := by
  obtain ⟨m,l,u,he⟩ := middle hA ha
  obtain ⟨n,k,v,hf⟩ := middle hB hb
  exact ⟨_,m,_,_,n,_,h,l,u,k,v,he,hf,hspan,
    h.endpoint hA hB true,h.endpoint hA hB false,
    fun _ hv ↦ h.forbid hA hB hv true,fun _ hv ↦ h.forbid hA hB hv false,
    fun _ hu ↦ h.swap.forbid hB hA hu true,fun _ hu ↦ h.swap.forbid hB hA hu false⟩

namespace Three
variable {A B : Die} {x m X y n Y : ℤ} (s : Three A B x m X y n Y)

def flags (A B : Die) (x m X y n Y : ℤ) (i : ℕ) : ℝ :=
  let f := fun k : ℕ ↦ if k == 0 then x else if k == 1 then m else X
  let g := fun k : ℕ ↦ if k == 0 then y else if k == 1 then n else Y
  let z := f (i/18) + g (i/6%3)
  if i%6 < 3 then A.indicator (z - g (i%6)) else B.indicator (z - f (i%6-3))

theorem bits (A B : Die) (x m X y n Y : ℤ) (i : ℕ) :
    flags A B x m X y n Y i = 0 ∨ flags A B x m X y n Y i = 1 := by
  unfold flags
  dsimp only
  split <;> exact Die.indicator_cases ..

include s
theorem hx : x ∈ A.light := by simp [s.al]
theorem hm : m ∈ A.light := by simp [s.al]
theorem hX : X ∈ A.light := by simp [s.al]
theorem hy : y ∈ B.light := by simp [s.bl]
theorem hn : n ∈ B.light := by simp [s.bl]
theorem hY : Y ∈ B.light := by simp [s.bl]

def data : Vars :=
  ⟨A.weight x,A.weight X,A.weight m,B.weight n,s.unif.fraction s.hx,s.unif.fraction s.hX,
    s.unif.fraction s.hm,s.unif.swap.fraction s.hn⟩

theorem equation {u v : ℤ} (hu : u ∈ A.light) (hv : v ∈ B.light) :
    A.weight x * B.coeff (u+v-x) + (A.weight m * B.coeff (u+v-m) +
      A.weight X * B.coeff (u+v-X)) +
      (A.indicator (u+v-y) * B.weight y + (A.indicator (u+v-n) * B.weight n +
        A.indicator (u+v-Y) * B.weight Y)) = 1 := by
  have he := s.unif.product_row hu hv
  rw [s.unif.expand,s.al,s.bl,
    sum_insert (by simp [s.xm.ne,(s.xm.trans s.mX).ne]),sum_pair s.mX.ne,
    sum_insert (by simp [s.yn.ne,(s.yn.trans s.nY).ne]),sum_pair s.nY.ne] at he
  exact he

end Three
end Letac.Grid

