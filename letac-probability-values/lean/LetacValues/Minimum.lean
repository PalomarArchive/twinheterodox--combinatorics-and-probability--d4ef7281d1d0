module

public import LetacValues.Three

@[expose] public section
noncomputable section
namespace Letac
open Finset
variable {A B : Die} {x y z : ℤ} {a m : ℝ}

def stepValue (a w : ℝ) := 1-a*w

/-- Hypothetical non-strict reverse of the minimum-weight bound. -/
structure Limit (A B : Die) (x : ℤ) (a m : ℝ) : Prop where
  eq : uniform A B
  light : A.light = {x}
  label : A.weight x = a
  range : 0 < a ∧ a < 1
  mem : m ∈ B.values
  minimal : ∀ y ∈ B.light, m ≤ B.weight y
  reverse : 1 ≤ (2+a)*m

namespace Limit
variable (h : Limit A B x a m)
include h

theorem pos : 0 < m := (h.eq.swap.values_range h.mem).1

theorem third : 1 < 3*m := by
  nlinarith [h.range.2,h.pos,h.reverse]

theorem end_mem : 1-a ∈ B.values := by
  have ha : A.light.Nonempty := h.light.symm ▸ singleton_nonempty _
  have hb : B.light.Nonempty := (h.eq.partner ha).imp (fun _ he ↦ he.1)
  have he := h.eq.endpoint ha hb true
  rw [show extreme true A.light ha = x from mem_singleton.mp (h.light ▸ extreme_mem ..),h.label] at he
  rw [show 1-a=B.weight (extreme true B.light hb) by linarith]
  exact mem_image_of_mem _ (extreme_mem ..)

theorem sum_low {S : Finset ℤ} (hs : S ⊆ B.light) :
    S.card*m ≤ ∑ i ∈ S, B.weight i := by
  have ht := sum_le_sum (s:=S) (f:=fun _ ↦ m) (g:=B.weight) (fun i hi ↦ h.minimal i (hs hi))
  rwa [sum_const,nsmul_eq_mul] at ht

theorem total (hz : z ∈ B.light) :
    ∑ y ∈ incoming A B x z, B.weight y = stepValue a (B.weight z) := by
  have eq := h.eq.incoming_one h.light hz
  rw [h.label] at eq
  unfold stepValue
  linarith

theorem size (hz : z ∈ B.light) (hn : stepValue a (B.weight z) ∉ B.values) :
    2 ≤ (incoming A B x z).card := by
  have hs := h.total hz
  by_contra! e
  have hc : (incoming A B x z).card = 1 := by
    by_contra ne
    have hempty := card_eq_zero.mp (show (incoming A B x z).card=0 by omega)
    rw [hempty,sum_empty,stepValue] at hs
    have := mul_lt_of_lt_one_right h.range.1 (h.eq.swap.fraction hz).2
    linarith [h.range.2]
  obtain ⟨j,hj⟩ := card_eq_one.mp hc
  rw [hj,sum_singleton] at hs
  have hmem : j ∈ incoming A B x z := by simp [hj]
  exact hn (mem_image.mpr ⟨j,(mem_incoming.mp hmem).1,hs⟩)

theorem missing {w : ℝ} (hw : w ∈ B.values) (hn : stepValue a w ∉ B.values) :
    w=m ∧ (2+a)*m=1 := by
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hw
  have hl := h.sum_low (S:=incoming A B x z) (filter_subset ..)
  rw [h.total hz,stepValue] at hl
  have ht := mul_le_mul_of_nonneg_right
    (show (2:ℝ) ≤ (incoming A B x z).card by exact_mod_cast h.size hz hn) h.pos.le
  have hm := h.minimal z hz
  have he : B.weight z=m := by
    by_contra ne
    have := mul_lt_mul_of_pos_left (lt_of_le_of_ne hm (Ne.symm ne)) h.range.1
    linarith [h.reverse]
  exact ⟨he,le_antisymm (by rw [he] at hl;linarith) h.reverse⟩

/-- The map on lighter weights misses the complementary endpoint.
Its restriction away from the minimum must therefore cover the rest. -/
theorem image :
    (B.values.erase m).image (stepValue a) = B.values.erase (1-a) := by
  have inj : Function.Injective (stepValue a) := by
    intro u v he
    exact mul_left_cancel₀ h.range.1.ne' (by unfold stepValue at he; linarith)
  apply eq_of_subset_of_card_le
  · intro w hw
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hw
    obtain ⟨hne,ht⟩ := mem_erase.mp ht
    refine mem_erase.mpr ⟨?_,?_⟩
    · have := mul_lt_of_lt_one_right h.range.1 (h.eq.swap.values_range ht).2
      unfold stepValue
      linarith
    · by_contra he
      exact hne (h.missing ht he).1
  · rw [card_image_of_injective _ inj,card_erase_of_mem h.end_mem,card_erase_of_mem h.mem]

end Limit
end Letac
