module

public import LetacValues.Minimum

@[expose] public section
noncomputable section
namespace Letac.Limit
open Finset
variable {A B : Die} {x y z : ℤ} {a m : ℝ} (h : Limit A B x a m)
include h

theorem absent : stepValue a m ∉ B.values := by
  intro hm
  have ne : stepValue a m ≠ 1-a := by
    have := mul_lt_of_lt_one_right h.range.1 (h.eq.swap.values_range h.mem).2
    unfold stepValue
    linarith
  have he : stepValue a m ∈ B.values.erase (1-a) := mem_erase.mpr ⟨ne,hm⟩
  rw [← h.image] at he
  obtain ⟨t,ht,eq⟩ := mem_image.mp he
  exact (mem_erase.mp ht).1 (mul_left_cancel₀ h.range.1.ne' (by unfold stepValue at eq;linarith))

theorem exact_limit : (2+a)*m = 1 := (h.missing h.mem h.absent).2

theorem upper : 2*m < 1 := by
  linarith [h.exact_limit,mul_pos h.range.1 h.pos]

theorem row_bound (z : ℤ) : ∑ i ∈ incoming A B x z, B.weight i ≤ 1 := by
  have hp : 0 ≤ B.coeff z := by
    unfold Die.coeff
    split
    · exact (h.eq.swap.weight_range (by assumption)).1.le
    · exact le_rfl
  have he := h.eq.row_zero_or_one (x+z)
  rw [h.eq.incoming_total h.light,h.label] at he
  rcases he with e|e <;> linarith [mul_nonneg h.range.1.le hp]

theorem pair (hi : y ∈ incoming A B x z) {w : ℤ} (hj : w ∈ incoming A B x z) (hne : y ≠ w) :
    incoming A B x z = {y,w} := by
  have lt : (incoming A B x z).card < 3 := by
    by_contra! e
    have ht := mul_le_mul_of_nonneg_right
      (show (3:ℝ) ≤ (incoming A B x z).card by exact_mod_cast e) h.pos.le
    linarith [h.third,h.row_bound z,h.sum_low (S:=incoming A B x z) (filter_subset ..)]
  exact (eq_of_subset_of_card_le (insert_subset hi (singleton_subset_iff.mpr hj))
    (by rw [card_pair hne];omega)).symm

theorem pred (hz : z ∈ B.light) (he : B.weight z=m) :
    ∃ y ∈ incoming A B x z, B.weight y=m := by
  have hn := h.absent
  rw [← he] at hn
  obtain ⟨i,hi,j,hj,hne⟩ := one_lt_card.mp (h.size hz hn)
  have ht := h.total hz
  rw [h.pair hi hj hne,sum_pair hne,stepValue,he] at ht
  have := h.minimal i (mem_incoming.mp hi).1
  have := h.minimal j (mem_incoming.mp hj).1
  exact ⟨i,hi,by linarith [h.exact_limit]⟩

theorem closed : Steps.closed (steps A x) (B.light.filter fun i ↦ B.weight i=m) := by
  intro z d e hd he hne hd' he'
  obtain ⟨pd,qd⟩ := mem_filter.mp hd'
  obtain ⟨pe,qe⟩ := mem_filter.mp he'
  have hi : z-d ∈ incoming A B x z :=
    mem_incoming.mpr ⟨pd,by rwa [show z-(z-d)=d by omega]⟩
  have hj : z-e ∈ incoming A B x z :=
    mem_incoming.mpr ⟨pe,by rwa [show z-(z-e)=e by omega]⟩
  have ne : z-d ≠ z-e := by omega
  have eq := h.eq.row_zero_or_one (x+z)
  rw [h.eq.incoming_total h.light,h.label,h.pair hi hj ne,sum_pair ne,qd,qe] at eq
  by_cases hl : z ∈ B.light
  · rw [Die.coeff_light hl] at eq
    refine mem_filter.mpr ⟨hl,mul_left_cancel₀ h.range.1.ne' ?_⟩
    rcases eq with e|e
    · linarith [mul_pos h.range.1 (h.eq.swap.fraction hl).1,h.pos]
    · linarith [h.exact_limit]
  · rw [h.eq.swap.coeff _ hl] at eq
    have hm := mul_lt_of_lt_one_right h.range.1 (h.eq.swap.values_range h.mem).2
    rcases B.indicator_cases z with e|e <;> rw [e] at eq <;>
      rcases eq with eq|eq <;> linarith [h.exact_limit,h.pos,h.upper]

end Letac.Limit
