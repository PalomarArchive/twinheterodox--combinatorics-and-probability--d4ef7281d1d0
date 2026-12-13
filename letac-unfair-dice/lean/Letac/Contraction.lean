module

public import Letac.Monochrome
public import Letac.Single

@[expose] public section
noncomputable section
namespace Letac.Counts
open Finset

/-- A strict affine contraction with nonzero slope cannot preserve a finite
set with two distinct values. Work with the smallest positive difference. -/
theorem constant {S : Finset ℤ} {b : ℤ → ℝ} {t C : ℝ} (ht : 0 < t ∧ t < 1)
    (h : ∀ i ∈ S, ∃ j ∈ S, b j = C - t*b i) :
    ∀ i ∈ S, ∀ j ∈ S, b i = b j := by
  let D := (S ×ˢ S).filter fun p ↦ b p.1 < b p.2
  have no : ¬ D.Nonempty := by
    intro hn
    obtain ⟨⟨i,j⟩,hm,hl⟩ := exists_min_image D (fun p ↦ b p.2 - b p.1) hn
    obtain ⟨hp,he⟩ := mem_filter.mp hm
    change b i < b j at he
    obtain ⟨u,hu,h₁⟩ := h i (mem_product.mp hp).1
    obtain ⟨v,hv,h₂⟩ := h j (mem_product.mp hp).2
    have h₃ := mul_lt_mul_of_pos_left he ht.1
    have hh : (v,u) ∈ D := mem_filter.mpr ⟨mem_product.mpr ⟨hv,hu⟩,
      show b v < b u by linarith⟩
    have hh' : b j - b i ≤ b u - b v := hl _ hh
    linarith [mul_lt_of_lt_one_left (sub_pos.mpr he) ht.2]
  intro i hi j hj
  rcases lt_trichotomy (b i) (b j) with e|e|e
  · exact False.elim (no ⟨(i,j),mem_filter.mpr ⟨mem_product.mpr ⟨hi,hj⟩,e⟩⟩)
  · exact e
  · exact False.elim (no ⟨(j,i),mem_filter.mpr ⟨mem_product.mpr ⟨hj,hi⟩,e⟩⟩)

theorem two_of_four {S : Finset ℤ} {b : ℤ → ℝ} {a : ℝ} (ha : 0 < a ∧ a < 1)
    (hs : S.card = 4)
    (h : ∀ i ∈ S, ∃ T ⊆ S.erase i, T.card = 2 ∧ a*b i + ∑ j ∈ T, b j = 1) :
    ∀ i ∈ S, ∀ j ∈ S, b i = b j := by
  refine constant (t := 1-a) (C := ∑ j ∈ S, b j - 1) ⟨sub_pos.mpr ha.2,by linarith [ha.1]⟩ ?_
  intro i hi
  obtain ⟨T,hT,ht,he⟩ := h i hi
  have hn : (S.erase i \ T).card = 1 := by
    rw [card_sdiff_of_subset hT,card_erase_of_mem hi,hs,ht]
  obtain ⟨j,hj⟩ := card_eq_one.mp hn
  have hjs : j ∈ S := (mem_erase.mp (mem_sdiff.mp (show j ∈ S.erase i \ T by simp [hj])).1).2
  refine ⟨j,hjs,?_⟩
  have hd := sum_sdiff (f := b) hT
  rw [hj,sum_singleton] at hd
  linarith only [hd,he,add_sum_erase S b hi]

theorem endpoint_count {a b v : ℝ} {l k : ℕ} (ha : 0 < a ∧ a < 1)
    (hb : 0 < b) (hl : 1 ≤ l ∧ l ≤ 3) (hv : v = 0 ∨ v = 1)
    (h : a*b+l*b=1) (e : a*(1-a)+v*(1-b)+k*b=1) :
    2 ≤ l ∧ a+b=1 := by
  have h₁ : (l:ℝ) ≤ 3 := by exact_mod_cast hl.2
  have h₂ : (1:ℝ) ≤ l := by exact_mod_cast hl.1
  have h₃ := mul_lt_of_lt_one_left hb ha.2
  have h₄ : 1 < 4*b := by nlinarith [mul_le_mul_of_nonneg_right h₁ hb.le]
  have ha' : a*(1-a) ≤ 1/4 := by nlinarith [sq_nonneg (2*a-1)]
  have hp := mul_pos ha.1 (sub_pos.mpr ha.2)
  have hz : v = 0 := by
    rcases hv with hv|hv
    · exact hv
    rw [hv] at e
    by_cases hk : k = 0
    · rw [hk,Nat.cast_zero] at e
      linarith
    · have hk' : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
      nlinarith [mul_le_mul_of_nonneg_right hk' hb.le]
  rw [hz] at e
  have hk : k = l := by
    rcases lt_trichotomy k l with hkl|hkl|hkl
    · have hu : (k:ℝ)+1 ≤ l := by exact_mod_cast (show k+1 ≤ l by omega)
      nlinarith [mul_le_mul_of_nonneg_right hu hb.le,mul_pos ha.1 hb]
    · exact hkl
    · have hu : (l:ℝ)+1 ≤ k := by exact_mod_cast (show l+1 ≤ k by omega)
      nlinarith [mul_le_mul_of_nonneg_right hu hb.le]
  rw [hk] at e
  have he : 1-a=b := mul_left_cancel₀ ha.1.ne' (by linarith)
  have hl' : l ≠ 1 := by
    intro hf
    rw [hf,Nat.cast_one] at h
    nlinarith [mul_lt_of_lt_one_right ha.1 (show b<1 by linarith [ha.1])]
  exact ⟨by omega,by linarith⟩

end Letac.Counts

