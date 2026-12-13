module

public import Letac.GridTree
public import Letac.TwoThree

@[expose] public section
noncomputable section
namespace Letac.Grid
open Finset

structure TwoFour (A B : Die) (x X y n r Y : ℤ) : Prop where
  unif : uniform A B
  xX : x < X
  yn : y < n
  nr : n < r
  rY : r < Y
  al : A.light = {x,X}
  bl : B.light = {y,n,r,Y}
  spans : X-x ≠ Y-y
  left : A.weight x + B.weight y = 1
  right : A.weight X + B.weight Y = 1
  a0 : ∀ v ∈ B.light, A.indicator (x+v-y) = 0
  a1 : ∀ v ∈ B.light, A.indicator (X+v-Y) = 0
  b0 : ∀ u ∈ A.light, B.indicator (y+u-x) = 0
  b1 : ∀ u ∈ A.light, B.indicator (Y+u-X) = 0

theorem makeTwoFour {A B : Die} (h : uniform A B) (ha : A.light.card = 2)
    (hb : B.light.card = 4) : ∃ x X y n r Y, TwoFour A B x X y n r Y := by
  have hA := card_pos.mp (show 0 < A.light.card by omega)
  have hB := card_pos.mp (show 0 < B.light.card by omega)
  let x := A.light.min' hA
  let X := A.light.max' hA
  let y := B.light.min' hB
  let Y := B.light.max' hB
  have hx : x ∈ A.light := min'_mem ..
  have hX : X ∈ A.light := max'_mem ..
  have hy : y ∈ B.light := min'_mem ..
  have hY : Y ∈ B.light := max'_mem ..
  have hlt : x < X := by
    obtain ⟨i,hi,j,hj,hn⟩ := one_lt_card.mp (show 1 < A.light.card by omega)
    have := A.light.min'_le _ hi
    have := A.light.le_max' _ hi
    have := A.light.min'_le _ hj
    have := A.light.le_max' _ hj
    omega
  have := inside_size hB (by omega)
  obtain ⟨a,ha',b,hb',hne⟩ := one_lt_card.mp (show 1 < (inside B hB).card by omega)
  obtain ⟨n,r,hn,hr,hnr⟩ : ∃ n r, n ∈ inside B hB ∧ r ∈ inside B hB ∧ n < r := by
    rcases lt_or_gt_of_ne hne with e|e
    · exact ⟨a,b,ha',hb',e⟩
    · exact ⟨b,a,hb',ha',e⟩
  obtain ⟨_,hn'⟩ := mem_erase.mp hn
  obtain ⟨hny,hnB⟩ := mem_erase.mp hn'
  obtain ⟨hrY,hr'⟩ := mem_erase.mp hr
  obtain ⟨_,hrB⟩ := mem_erase.mp hr'
  have l : y < n := lt_of_le_of_ne (B.light.min'_le _ hnB) hny.symm
  have u : r < Y := lt_of_le_of_ne (B.light.le_max' _ hrB) hrY
  have he : A.light = {x,X} := by
    symm
    exact eq_of_subset_of_card_le (insert_subset hx (singleton_subset_iff.mpr hX))
      (by rw [card_pair hlt.ne,ha])
  have hf : B.light = {y,n,r,Y} := by
    symm
    exact eq_of_subset_of_card_le
      (insert_subset hy (insert_subset hnB (insert_subset hrB (singleton_subset_iff.mpr hY))))
      (by rw [card_insert_of_notMem (by simp [l.ne,(l.trans hnr).ne,(l.trans (hnr.trans u)).ne]),
        card_insert_of_notMem (by simp [hnr.ne,(hnr.trans u).ne]),card_pair u.ne,hb])
  exact ⟨x,X,y,n,r,Y,h,hlt,l,hnr,u,he,hf,h.different_light_widths hA hB,
    h.endpoint hA hB true,h.endpoint hA hB false,
    fun _ hv ↦ h.forbid hA hB hv true,fun _ hv ↦ h.forbid hA hB hv false,
    fun _ hu ↦ h.swap.forbid hB hA hu true,fun _ hu ↦ h.swap.forbid hB hA hu false⟩

namespace TwoFour
variable {A B : Die} {x X y n r Y : ℤ} (s : TwoFour A B x X y n r Y)

def flags (A B : Die) (x X y n r Y : ℤ) (i : ℕ) : ℝ :=
  let f := fun k : ℕ ↦ if k == 0 then x else X
  let g := fun k : ℕ ↦ if k == 0 then y else if k == 1 then n else if k == 2 then r else Y
  let z := f (i/24) + g (i/6%4)
  if i%6 < 4 then A.indicator (z - g (i%6)) else B.indicator (z - f (i%6-4))

theorem bits (A B : Die) (x X y n r Y : ℤ) (i : ℕ) :
    flags A B x X y n r Y i = 0 ∨ flags A B x X y n r Y i = 1 := by
  unfold flags
  dsimp only
  split <;> exact Die.indicator_cases ..

include s
theorem hx : x ∈ A.light := by simp [s.al]
theorem hX : X ∈ A.light := by simp [s.al]
theorem hy : y ∈ B.light := by simp [s.bl]
theorem hn : n ∈ B.light := by simp [s.bl]
theorem hr : r ∈ B.light := by simp [s.bl]
theorem hY : Y ∈ B.light := by simp [s.bl]

def data : Vars :=
  ⟨A.weight x,A.weight X,B.weight n,B.weight r,s.unif.fraction s.hx,s.unif.fraction s.hX,
    s.unif.swap.fraction s.hn,s.unif.swap.fraction s.hr⟩

theorem expand (z : ℤ) (hz : row A B z = 1) :
    A.weight x * B.coeff (z-x) + A.weight X * B.coeff (z-X) +
      (A.indicator (z-y) * B.weight y + (A.indicator (z-n) * B.weight n +
        (A.indicator (z-r)* B.weight r + A.indicator (z-Y)*B.weight Y))) = 1 := by
  rw [s.unif.expand,s.al,s.bl,sum_pair s.xX.ne,
    sum_insert (by simp [s.yn.ne,(s.yn.trans s.nr).ne,(s.yn.trans (s.nr.trans s.rY)).ne]),
    sum_insert (by simp [s.nr.ne,(s.nr.trans s.rY).ne]),sum_pair s.rY.ne] at hz
  exact hz

theorem equation {u v : ℤ} (hu : u ∈ A.light) (hv : v ∈ B.light) :
    A.weight x * B.coeff (u+v-x) + A.weight X * B.coeff (u+v-X) +
      (A.indicator (u+v-y) * B.weight y + (A.indicator (u+v-n) * B.weight n +
        (A.indicator (u+v-r)* B.weight r + A.indicator (u+v-Y)*B.weight Y))) = 1 :=
  s.expand _ (s.unif.product_row hu hv)

theorem withUnit {z v : ℤ} (hv : v ∈ B.light) (hu : A.indicator (z-v) = 1) :
    row A B z = 1 :=
  s.unif.row_one ⟨(z-v,v),mem_filter.mpr ⟨mem_pairs.mpr
    ⟨(Die.indicator_one hu).1,(mem_filter.mp hv).1,by omega⟩,Or.inr hv⟩⟩

end TwoFour
end Letac.Grid

