module

public import Letac.Five

@[expose] public section
noncomputable section
namespace Letac
open Finset
variable {A B : Die} {x y u i j : ℤ}

def participants (A B : Die) (x y : ℤ) :=
  ((pairs A B (x+y)).erase (x,y)).image Prod.snd

theorem uniform.participant (h : uniform A B) (ha : A.light = {x}) (hb : B.light.Nonempty)
    (hy : y ∈ B.light) (hj : j ∈ participants A B x y) :
    j ∈ inside B hb ∧ j ≠ y ∧ (x+y-j) ∈ A.labels ∧ (x+y-j) ∉ A.light := by
  obtain ⟨⟨u,v⟩,hv,e⟩ := mem_image.mp hj
  change v = j at e
  subst v
  obtain ⟨hn,hm⟩ := mem_erase.mp hv
  obtain ⟨hu,hv',hne⟩ := h.other ha hb hy hm hn
  obtain ⟨hl,_,he⟩ := mem_pairs.mp hm
  rw [show x+y-j=u by omega]
  exact ⟨hv',hne,hl,hu⟩

theorem uniform.participants_eq (h : uniform A B) (ha : A.light = {x}) (hb : B.light.Nonempty)
    (hy : y ∈ B.light) :
    (participants A B x y).Nonempty ∧ participants A B x y ⊆ inside B hb ∧
    y ∉ participants A B x y ∧ A.weight x*B.weight y +
      ∑ j ∈ participants A B x y, B.weight j = 1 := by
  have hx : x ∈ A.light := by simp [ha]
  have he : (x,y) ∈ pairs A B (x+y) :=
    mem_pairs.mpr ⟨(mem_filter.mp hx).1,(mem_filter.mp hy).1,rfl⟩
  let R := (pairs A B (x+y)).erase (x,y)
  obtain ⟨u,v,hm,hn⟩ := h.competitor hx (mem_filter.mp hy).1
  refine ⟨⟨v,mem_image.mpr ⟨(u,v),mem_erase.mpr ⟨hn,hm⟩,rfl⟩⟩,
    fun _ hj ↦ (h.participant ha hb hy hj).1,
    fun hj ↦ (h.participant ha hb hy hj).2.1 rfl,?_⟩
  have hinj : Set.InjOn Prod.snd (R : Set (ℤ × ℤ)) := by
    rintro ⟨a,b⟩ h₁ ⟨c,d⟩ h₂ e
    have := (mem_pairs.mp (mem_erase.mp h₁).2).2.2
    have := (mem_pairs.mp (mem_erase.mp h₂).2).2.2
    change b = d at e
    rw [Prod.mk.injEq]
    omega
  have hsum := h.normalized (show (pairs A B (x+y)).Nonempty from ⟨_,he⟩)
  rw [← sum_erase_add _ _ he] at hsum
  change A.weight x*B.weight y + ∑ j ∈ R.image Prod.snd, B.weight j = 1
  rw [sum_image hinj,add_comm]
  refine Eq.trans ?_ hsum
  apply congrArg (· + A.weight x * B.weight y)
  apply sum_congr rfl
  rintro ⟨a,b⟩ hp
  obtain ⟨hn',hm'⟩ := mem_erase.mp hp
  dsimp
  rw [h.unit (mem_pairs.mp hm').1 (h.other ha hb hy hm' hn').1,one_mul]

theorem uniform.mate_sum (h : uniform A B) (ha : A.light = {x}) (hb : B.light.Nonempty)
    (hu : u ∈ A.labels) (hm : u ∉ A.light) (hn : u ≠ A.labels.min' A.nonempty) :
    let T := (pairs A B (u+B.light.min' hb)).image Prod.snd
    T ⊆ B.light ∧ ∑ i ∈ T, B.weight i = 1 := by
  let P := pairs A B (u+B.light.min' hb)
  have hinj : Set.InjOn Prod.snd (P : Set (ℤ × ℤ)) := by
    rintro ⟨a,b⟩ h₁ ⟨c,d⟩ h₂ e
    have := (mem_pairs.mp h₁).2.2
    have := (mem_pairs.mp h₂).2.2
    change b = d at e
    rw [Prod.mk.injEq]
    omega
  change P.image Prod.snd ⊆ B.light ∧ ∑ i ∈ P.image Prod.snd, B.weight i = 1
  constructor
  · intro j hj
    obtain ⟨⟨c,d⟩,hc,hj'⟩ := mem_image.mp hj
    rw [← hj']
    exact (h.mate ha hb hu hm hn hc).2
  · have hne : P.Nonempty := ⟨_,mem_pairs.mpr ⟨hu,(mem_filter.mp (min'_mem _ hb)).1,rfl⟩⟩
    rw [sum_image hinj]
    refine Eq.trans ?_ (h.normalized hne)
    apply sum_congr rfl
    rintro ⟨a,b⟩ hp
    dsimp
    rw [h.unit (mem_pairs.mp hp).1 (h.mate ha hb hu hm hn hp).1,one_mul]

theorem uniform.shared (h : uniform A B) (ha : A.light = {x}) (hb : B.light.Nonempty)
    (hi : i ∈ inside B hb)
    (hk : j ∈ participants A B x (B.light.min' hb)) (hj : j ∈ participants A B x i) :
    ∃ S : Finset ℤ, S ⊆ inside B hb ∧ i ∈ S ∧
      ((∑ a ∈ S, B.weight a) = A.weight x ∨
       (∑ a ∈ S, B.weight a) + (1-A.weight x) = A.weight x) := by
  let y := B.light.min' hb
  let Y := B.light.max' hb
  let u := x+i-j
  let v := x+y-j
  have hy : y ∈ B.light := min'_mem ..
  have hY : Y ∈ B.light := max'_mem ..
  have hA : A.light.Nonempty := ha.symm ▸ singleton_nonempty _
  have hf := inside_light hi
  obtain ⟨_,_,hu,hum⟩ := h.participant ha hb hf hj
  obtain ⟨_,_,hv,hvm⟩ := h.participant ha hb hy hk
  have hp : (v,i) ∈ pairs A B (u+y) := mem_pairs.mpr ⟨hv,(mem_filter.mp hf).1,by omega⟩
  obtain ⟨hiY,hi'⟩ := mem_erase.mp hi
  have hiy := (mem_erase.mp hi').1
  have hn : u ≠ A.labels.min' A.nonempty := by
    intro e
    obtain ⟨eq,hs⟩ := h.edge hA hb true
    have he : extreme true A.light hA = x := mem_singleton.mp (ha ▸ extreme_mem ..)
    rw [eq,he] at hs
    change pairs A B (A.labels.min' A.nonempty + y) =
      {(x,B.labels.min' B.nonempty),(A.labels.min' A.nonempty,y)} at hs
    rw [e,hs,mem_insert,mem_singleton,Prod.mk.injEq,Prod.mk.injEq] at hp
    rcases hp with hp|hp
    · exact hvm (by rw [ha,mem_singleton];exact hp.1)
    · exact hiy hp.2
  let T := (pairs A B (u+y)).image Prod.snd
  obtain ⟨ht,hwt⟩ := h.mate_sum ha hb hu hum hn
  have hyt : y ∈ T := mem_image.mpr ⟨(u,y),mem_pairs.mpr ⟨hu,(mem_filter.mp hy).1,rfl⟩,rfl⟩
  have hit : i ∈ T := mem_image.mpr ⟨(v,i),hp,rfl⟩
  refine ⟨(T.erase y).erase Y,erase_subset_erase Y (erase_subset_erase y ht),
    mem_erase.mpr ⟨hiY,mem_erase.mpr ⟨hiy,hit⟩⟩,?_⟩
  have hl := h.endpoint hA hb true
  have hr := h.endpoint hA hb false
  rw [show extreme true A.light hA = x from mem_singleton.mp (ha ▸ extreme_mem ..)] at hl
  rw [show extreme false A.light hA = x from mem_singleton.mp (ha ▸ extreme_mem ..)] at hr
  change A.weight x+B.weight y = 1 at hl
  change A.weight x+B.weight Y = 1 at hr
  change ∑ a ∈ T, B.weight a = 1 at hwt
  rw [← sum_erase_add _ _ hyt] at hwt
  by_cases h₀ : Y ∈ T.erase y
  · rw [← sum_erase_add _ _ h₀] at hwt
    right
    linarith
  · rw [erase_eq_of_notMem h₀]
    left
    linarith

end Letac
