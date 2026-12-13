module

public import LetacValues.MinimumRows
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section
noncomputable section
namespace Letac
open Finset
variable {A B : Die} {x y z : ℤ} {a m : ℝ}

theorem Limit.successor (h : Limit A B x a m) (hy : y ∈ B.light) (he : B.weight y=m) :
    ∃ d ∈ steps A x, y+d ∈ B.light ∧ B.weight (y+d)=m := by
  let Y := B.light.filter fun i ↦ B.weight i=m
  have pred (w) (hw : w ∈ Y) : ∃ d ∈ steps A x, w-d ∈ Y := by
    obtain ⟨hw,hm⟩ := mem_filter.mp hw
    obtain ⟨j,hj,he⟩ := h.pred hw hm
    obtain ⟨hl,hs⟩ := mem_incoming.mp hj
    exact ⟨w-j,hs,by rw [show w-(w-j)=j by omega];exact mem_filter.mpr ⟨hl,he⟩⟩
  obtain ⟨d,hd,ht⟩ := Steps.successor h.closed pred (p:=y) (mem_filter.mpr ⟨hy,he⟩)
  exact ⟨d,hd,mem_filter.mp ht⟩

theorem Limit.impossible (h : Limit A B x a m) : False := by
  by_cases hb : m=1-a
  · have ha : A.light.Nonempty := h.light.symm ▸ singleton_nonempty _
    have hB : B.light.Nonempty := (h.eq.partner ha).imp (fun _ he ↦ he.1)
    have he := h.eq.endpoint ha hB true
    rw [show extreme true A.light ha = x from mem_singleton.mp (h.light ▸ extreme_mem ..),h.label] at he
    change a + B.weight (B.light.min' hB) = 1 at he
    apply h.eq.no_cycle h.light hB (Y:=B.light.filter fun i ↦ B.weight i=m)
      (filter_subset ..) (mem_filter.mpr ⟨min'_mem ..,by linarith⟩) h.closed
    intro w hw
    obtain ⟨hw,hm⟩ := mem_filter.mp hw
    obtain ⟨j,hj,hj'⟩ := h.pred hw hm
    exact ⟨j,hj,mem_filter.mpr ⟨(mem_incoming.mp hj).1,hj'⟩⟩
  have hm : m ∈ B.values.erase (1-a) := mem_erase.mpr ⟨hb,h.mem⟩
  rw [← h.image] at hm
  obtain ⟨w,hw,hf⟩ := mem_image.mp hm
  obtain ⟨hw',hw⟩ := mem_erase.mp hw
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hw
  have ht := (h.total hz).trans hf
  have hs : (incoming A B x z).card = 1 := by
    have hl := h.sum_low (S:=incoming A B x z) (filter_subset ..)
    have hp := h.pos
    by_contra e
    by_cases hc : (incoming A B x z).card=0
    · rw [card_eq_zero.mp hc,sum_empty] at ht
      linarith
    · have hh : (2:ℝ) ≤ (incoming A B x z).card := by
        exact_mod_cast (show 2 ≤ (incoming A B x z).card by omega)
      linarith [mul_le_mul_of_nonneg_right hh hp.le]
  obtain ⟨y,hy⟩ := card_eq_one.mp hs
  rw [hy,sum_singleton] at ht
  obtain ⟨hyl,hstep⟩ := mem_incoming.mp
    (show y ∈ incoming A B x z by rw [hy];simp)
  obtain ⟨d,hd,hv,hvm⟩ := h.successor hyl ht
  have hi : z ∈ incoming A B x (z+d) :=
    mem_incoming.mpr ⟨hz,by rwa [show z+d-z=d by omega]⟩
  have hj : y+d ∈ incoming A B x (z+d) :=
    mem_incoming.mpr ⟨hv,by rwa [show z+d-(y+d)=z-y by omega]⟩
  have hn : z ≠ y+d := fun e ↦ hw' (e.symm ▸ hvm)
  have hu := h.row_bound (z+d)
  rw [h.pair hi hj hn,sum_pair hn,hvm] at hu
  unfold stepValue at hf
  linarith [mul_lt_of_lt_one_left (h.eq.swap.fraction hz).1 h.range.2]

theorem uniform.minimum_weight (h : uniform A B) (hx : A.light = {x})
    (hy : y ∈ B.labels) (hm : ∀ j ∈ B.labels, B.weight y ≤ B.weight j) :
    B.weight y < 1/(2+A.weight x) ∧ B.weight y < Real.sqrt 2 - 1 := by
  have hl : x ∈ A.light := by simp [hx]
  have ha := h.fraction hl
  have hB : B.light.Nonempty := (h.partner ⟨x,hl⟩).imp (fun _ he ↦ he.1)
  obtain ⟨j,hj,he⟩ := h.forced hx hB
  have hu := hm j (mem_filter.mp hj).1
  rw [he] at hu
  have hyl : y ∈ B.light := by
    by_contra e
    rw [h.swap.unit hy e] at hu
    exact ha.2.not_ge hu
  have hp := (h.swap.fraction hyl).1
  have hb : (2+A.weight x)*B.weight y < 1 := by
    by_contra! e
    exact Limit.impossible ⟨h,hx,rfl,ha,mem_image_of_mem _ hyl,
      fun i hi ↦ hm i (mem_filter.mp hi).1,e⟩
  constructor
  · exact (lt_div_iff₀ (by linarith [ha.1])).mpr (by linarith)
  · have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    have ht := mul_le_mul_of_nonneg_right hu hp.le
    nlinarith [Real.sqrt_nonneg 2]

end Letac
