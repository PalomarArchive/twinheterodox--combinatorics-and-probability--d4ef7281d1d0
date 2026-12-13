module

public import Letac.Three
public import Letac.TwoFour
public import Letac.Wide

@[expose] public section
noncomputable section
namespace Letac.Wide
open Finset

theorem mixed_separate {A B : Die} (h : uniform A B) {u v w j : ℤ}
    (hj : j ∈ B.light) (he : u+v=w+j)
    (ha : A.indicator u = 1) (hb : B.indicator v = 1) (hw : A.indicator w = 1) : False := by
  obtain ⟨hu,hu'⟩ := Die.indicator_one ha
  obtain ⟨hv,hv'⟩ := Die.indicator_one hb
  have hs := h.unique (mem_pairs.mpr ⟨hu,hv,he⟩) hu' hv'
  have hp : (w,j) ∈ pairs A B (w+j) :=
    mem_pairs.mpr ⟨(Die.indicator_one hw).1,(mem_filter.mp hj).1,rfl⟩
  rw [hs,mem_singleton,Prod.mk.injEq] at hp
  exact hv' (hp.2 ▸ hj)

theorem units_separate {A B : Die} (h : uniform A B) {u v w j : ℤ}
    (he : u+v=w+j) (hn : u ≠ w)
    (ha : A.indicator u = 1) (hb : B.indicator v = 1)
    (hw : A.indicator w = 1) (hj : B.indicator j = 1) : False := by
  obtain ⟨hu,hu'⟩ := Die.indicator_one ha
  obtain ⟨hv,hv'⟩ := Die.indicator_one hb
  have hs := h.unique (mem_pairs.mpr ⟨hu,hv,he⟩) hu' hv'
  have hp : (w,j) ∈ pairs A B (w+j) :=
    mem_pairs.mpr ⟨(Die.indicator_one hw).1,(Die.indicator_one hj).1,rfl⟩
  rw [hs,mem_singleton,Prod.mk.injEq] at hp
  exact hn hp.1.symm

private theorem ordered_triple {S : Finset ℤ} (h : S.card = 3) :
    ∃ n r t, n ∈ S ∧ r ∈ S ∧ t ∈ S ∧ n < r ∧ r < t := by
  obtain ⟨i,j,k,hij,hik,hjk,hi⟩ := card_eq_three.mp h
  have aux (a b c : ℤ) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
      (e : a < b) (f : b < c) : ∃ n r t, n ∈ S ∧ r ∈ S ∧ t ∈ S ∧ n < r ∧ r < t :=
    ⟨a,b,c,ha,hb,hc,e,f⟩
  have pi : i ∈ S := by simp [hi]
  have pj : j ∈ S := by simp [hi]
  have pk : k ∈ S := by simp [hi]
  by_cases hijk : i < j ∧ j < k
  · exact aux _ _ _ pi pj pk hijk.1 hijk.2
  by_cases hikj : i < k ∧ k < j
  · exact aux _ _ _ pi pk pj hikj.1 hikj.2
  by_cases hjik : j < i ∧ i < k
  · exact aux _ _ _ pj pi pk hjik.1 hjik.2
  by_cases hjki : j < k ∧ k < i
  · exact aux _ _ _ pj pk pi hjki.1 hjki.2
  by_cases hkij : k < i ∧ i < j
  · exact aux _ _ _ pk pi pj hkij.1 hkij.2
  by_cases hkji : k < j ∧ j < i
  · exact aux _ _ _ pk pj pi hkji.1 hkji.2
  omega

structure ThreeFour (A B : Die) (x m X y n r Y : ℤ) : Prop where
  unif : uniform A B
  xm : x < m
  mX : m < X
  yn : y < n
  nr : n < r
  rY : r < Y
  al : A.light = {x,m,X}
  bl : B.light = {y,n,r,Y}
  spans : X-x ≠ Y-y
  left : A.weight x + B.weight y = 1
  right : A.weight X + B.weight Y = 1
  a0 : ∀ v ∈ B.light, A.indicator (x+v-y) = 0
  a1 : ∀ v ∈ B.light, A.indicator (X+v-Y) = 0
  b0 : ∀ u ∈ A.light, B.indicator (y+u-x) = 0
  b1 : ∀ u ∈ A.light, B.indicator (Y+u-X) = 0

theorem makeThreeFour {A B : Die} (h : uniform A B) (ha : A.light.card = 3)
    (hb : B.light.card = 4) : ∃ x m X y n r Y, ThreeFour A B x m X y n r Y := by
  have hA := card_pos.mp (show 0 < A.light.card by omega)
  have hB := card_pos.mp (show 0 < B.light.card by omega)
  let x := A.light.min' hA
  let X := A.light.max' hA
  let y := B.light.min' hB
  let Y := B.light.max' hB
  obtain ⟨m,lm,um,he⟩ := Grid.middle hA ha
  have hy : y ∈ B.light := min'_mem ..
  have hY : Y ∈ B.light := max'_mem ..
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
  have hf : B.light = {y,n,r,Y} := by
    symm
    exact eq_of_subset_of_card_le
      (insert_subset hy (insert_subset hnB (insert_subset hrB (singleton_subset_iff.mpr hY))))
      (by rw [card_insert_of_notMem (by simp [l.ne,(l.trans hnr).ne,(l.trans (hnr.trans u)).ne]),
        card_insert_of_notMem (by simp [hnr.ne,(hnr.trans u).ne]),card_pair u.ne,hb])
  exact ⟨x,m,X,y,n,r,Y,h,lm,um,l,hnr,u,he,hf,h.different_light_widths hA hB,
    h.endpoint hA hB true,h.endpoint hA hB false,
    fun _ hv ↦ h.forbid hA hB hv true,fun _ hv ↦ h.forbid hA hB hv false,
    fun _ hu ↦ h.swap.forbid hB hA hu true,fun _ hu ↦ h.swap.forbid hB hA hu false⟩

namespace ThreeFour
variable {A B : Die} {x m X y n r Y : ℤ} (s : ThreeFour A B x m X y n r Y)

def flags (A B : Die) (x m X y n r Y : ℤ) (i : ℕ) : ℝ :=
  let f := fun k : ℕ ↦ if k == 0 then x else if k == 1 then m else X
  let g := fun k : ℕ ↦ if k == 0 then y else if k == 1 then n else if k == 2 then r else Y
  let z := f (i/28) + g (i/7%4)
  if i%7 < 4 then A.indicator (z - g (i%7)) else B.indicator (z - f (i%7-4))

theorem bits (A B : Die) (x m X y n r Y : ℤ) (i : ℕ) :
    flags A B x m X y n r Y i = 0 ∨ flags A B x m X y n r Y i = 1 := by
  unfold flags
  dsimp only
  split <;> exact Die.indicator_cases ..

include s
theorem hx : x ∈ A.light := by simp [s.al]
theorem hm : m ∈ A.light := by simp [s.al]
theorem hX : X ∈ A.light := by simp [s.al]
theorem hy : y ∈ B.light := by simp [s.bl]
theorem hn : n ∈ B.light := by simp [s.bl]
theorem hr : r ∈ B.light := by simp [s.bl]
theorem hY : Y ∈ B.light := by simp [s.bl]

def data : Vars :=
  ⟨⟨A.weight x,A.weight X,A.weight m,B.weight n,s.unif.fraction s.hx,s.unif.fraction s.hX,
    s.unif.fraction s.hm,s.unif.swap.fraction s.hn⟩,B.weight r,s.unif.swap.fraction s.hr⟩

theorem expand (z : ℤ) (hz : row A B z = 1) :
    (A.weight x * B.coeff (z-x) + (A.weight m * B.coeff (z-m) + A.weight X * B.coeff (z-X))) +
      (A.indicator (z-y) * B.weight y + (A.indicator (z-n) * B.weight n + (A.indicator (z-r) * B.weight r + A.indicator (z-Y) * B.weight Y))) = 1 := by
  rw [s.unif.expand,s.al,s.bl,
    sum_insert (by simp only [mem_insert,mem_singleton];have := s.xm;have := s.mX;omega),
    sum_pair s.mX.ne,
    sum_insert (by simp only [mem_insert,mem_singleton];have := s.yn;have := s.nr;have := s.rY;omega),
    sum_insert (by simp only [mem_insert,mem_singleton];have := s.yn;have := s.nr;have := s.rY;omega),
    sum_pair s.rY.ne] at hz
  exact hz

theorem equation {u v : ℤ} (hu : u ∈ A.light) (hv : v ∈ B.light) :
    (A.weight x * B.coeff (u+v-x) + (A.weight m * B.coeff (u+v-m) + A.weight X * B.coeff (u+v-X))) +
      (A.indicator (u+v-y) * B.weight y + (A.indicator (u+v-n) * B.weight n + (A.indicator (u+v-r) * B.weight r + A.indicator (u+v-Y) * B.weight Y))) = 1 :=
  s.expand _ (s.unif.product_row hu hv)

theorem withUnit {z v : ℤ} (hv : v ∈ B.light) (hu : A.indicator (z-v) = 1) :
    row A B z = 1 :=
  s.unif.row_one ⟨(z-v,v),mem_filter.mpr ⟨mem_pairs.mpr
    ⟨(Die.indicator_one hu).1,(mem_filter.mp hv).1,by omega⟩,Or.inr hv⟩⟩

end ThreeFour

structure TwoFive (A B : Die) (x X y n r t Y : ℤ) : Prop where
  unif : uniform A B
  xX : x < X
  yn : y < n
  nr : n < r
  rt : r < t
  tY : t < Y
  al : A.light = {x,X}
  bl : B.light = {y,n,r,t,Y}
  spans : X-x ≠ Y-y
  left : A.weight x + B.weight y = 1
  right : A.weight X + B.weight Y = 1
  a0 : ∀ v ∈ B.light, A.indicator (x+v-y) = 0
  a1 : ∀ v ∈ B.light, A.indicator (X+v-Y) = 0
  b0 : ∀ u ∈ A.light, B.indicator (y+u-x) = 0
  b1 : ∀ u ∈ A.light, B.indicator (Y+u-X) = 0

theorem makeTwoFive {A B : Die} (h : uniform A B) (ha : A.light.card = 2)
    (hb : B.light.card = 5) : ∃ x X y n r t Y, TwoFive A B x X y n r t Y := by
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
  obtain ⟨n,r,t,hn,hr,ht,hnr,hrt⟩ := ordered_triple (S := inside B hB) (by omega)
  obtain ⟨_,hn'⟩ := mem_erase.mp hn
  obtain ⟨hny,hnB⟩ := mem_erase.mp hn'
  obtain ⟨htY,ht'⟩ := mem_erase.mp ht
  obtain ⟨_,htB⟩ := mem_erase.mp ht'
  have hrB := inside_light hr
  have l : y < n := lt_of_le_of_ne (B.light.min'_le _ hnB) hny.symm
  have u : t < Y := lt_of_le_of_ne (B.light.le_max' _ htB) htY
  have he : A.light = {x,X} := by
    symm
    exact eq_of_subset_of_card_le (insert_subset hx (singleton_subset_iff.mpr hX))
      (by rw [card_pair hlt.ne,ha])
  have hf : B.light = {y,n,r,t,Y} := by
    symm
    exact eq_of_subset_of_card_le
      (insert_subset hy (insert_subset hnB (insert_subset hrB
        (insert_subset htB (singleton_subset_iff.mpr hY)))))
      (by rw [card_insert_of_notMem (by simp only [mem_insert,mem_singleton];omega),
        card_insert_of_notMem (by simp only [mem_insert,mem_singleton];omega),
        card_insert_of_notMem (by simp only [mem_insert,mem_singleton];omega),card_pair u.ne,hb])
  exact ⟨x,X,y,n,r,t,Y,h,hlt,l,hnr,hrt,u,he,hf,h.different_light_widths hA hB,
    h.endpoint hA hB true,h.endpoint hA hB false,
    fun _ hv ↦ h.forbid hA hB hv true,fun _ hv ↦ h.forbid hA hB hv false,
    fun _ hu ↦ h.swap.forbid hB hA hu true,fun _ hu ↦ h.swap.forbid hB hA hu false⟩

namespace TwoFive
variable {A B : Die} {x X y n r t Y : ℤ} (s : TwoFive A B x X y n r t Y)

def flags (A B : Die) (x X y n r t Y : ℤ) (i : ℕ) : ℝ :=
  let f := fun k : ℕ ↦ if k == 0 then x else X
  let g := fun k : ℕ ↦ if k == 0 then y else if k == 1 then n else if k == 2 then r else if k == 3 then t else Y
  let z := f (i/35) + g (i/7%5)
  if i%7 < 5 then A.indicator (z - g (i%7)) else B.indicator (z - f (i%7-5))

theorem bits (A B : Die) (x X y n r t Y : ℤ) (i : ℕ) :
    flags A B x X y n r t Y i = 0 ∨ flags A B x X y n r t Y i = 1 := by
  unfold flags
  dsimp only
  split <;> exact Die.indicator_cases ..

include s
theorem hx : x ∈ A.light := by simp [s.al]
theorem hX : X ∈ A.light := by simp [s.al]
theorem hy : y ∈ B.light := by simp [s.bl]
theorem hn : n ∈ B.light := by simp [s.bl]
theorem hr : r ∈ B.light := by simp [s.bl]
theorem ht : t ∈ B.light := by simp [s.bl]
theorem hY : Y ∈ B.light := by simp [s.bl]

def data : Vars :=
  ⟨⟨A.weight x,A.weight X,B.weight n,B.weight r,s.unif.fraction s.hx,s.unif.fraction s.hX,
    s.unif.swap.fraction s.hn,s.unif.swap.fraction s.hr⟩,B.weight t,s.unif.swap.fraction s.ht⟩

theorem expand (z : ℤ) (hz : row A B z = 1) :
    (A.weight x * B.coeff (z-x) + A.weight X * B.coeff (z-X)) +
      (A.indicator (z-y) * B.weight y + (A.indicator (z-n) * B.weight n + (A.indicator (z-r) * B.weight r + (A.indicator (z-t) * B.weight t + A.indicator (z-Y) * B.weight Y)))) = 1 := by
  rw [s.unif.expand,s.al,s.bl,
    sum_pair s.xX.ne,
    sum_insert (by simp only [mem_insert,mem_singleton];have := s.yn;have := s.nr;have := s.rt;have := s.tY;omega),
    sum_insert (by simp only [mem_insert,mem_singleton];have := s.yn;have := s.nr;have := s.rt;have := s.tY;omega),
    sum_insert (by simp only [mem_insert,mem_singleton];have := s.yn;have := s.nr;have := s.rt;have := s.tY;omega),
    sum_pair s.tY.ne] at hz
  exact hz

theorem equation {u v : ℤ} (hu : u ∈ A.light) (hv : v ∈ B.light) :
    (A.weight x * B.coeff (u+v-x) + A.weight X * B.coeff (u+v-X)) +
      (A.indicator (u+v-y) * B.weight y + (A.indicator (u+v-n) * B.weight n + (A.indicator (u+v-r) * B.weight r + (A.indicator (u+v-t) * B.weight t + A.indicator (u+v-Y) * B.weight Y)))) = 1 :=
  s.expand _ (s.unif.product_row hu hv)

theorem withUnit {z v : ℤ} (hv : v ∈ B.light) (hu : A.indicator (z-v) = 1) :
    row A B z = 1 :=
  s.unif.row_one ⟨(z-v,v),mem_filter.mpr ⟨mem_pairs.mpr
    ⟨(Die.indicator_one hu).1,(mem_filter.mp hv).1,by omega⟩,Or.inr hv⟩⟩

end TwoFive

end Letac.Wide
