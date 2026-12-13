module

public import Letac.Triple

@[expose] public section
noncomputable section
namespace Letac
open Finset

variable {A B : Die} {x i j k : ℤ} {a b d : ℝ}

theorem fraction_bounds (ha : 0 < a ∧ a < 1) (hd : 0 < d ∧ d < 1) :
    0 < d ∧ d < 1 ∧ 0 < a*d ∧ a*d < d ∧ a*d < a ∧ a+d < 1+a*d :=
  ⟨hd.1,hd.2,mul_pos ha.1 hd.1,mul_lt_of_lt_one_left hd.1 ha.2,
    mul_lt_of_lt_one_right ha.1 hd.2,by linarith [mul_pos (sub_pos.mpr ha.2) (sub_pos.mpr hd.2)]⟩

theorem fraction_order (ha : 0 < a ∧ a < 1) (u v : ℝ) :
    (u = v ∧ a*u = a*v) ∨ (a*u < a*v ∧ u-a*u < v-a*v) ∨
      (a*v < a*u ∧ v-a*v < u-a*u) := by
  rcases lt_trichotomy u v with e|e|e
  · exact Or.inr (Or.inl ⟨mul_lt_mul_of_pos_left e ha.1,
      by linarith [mul_lt_mul_of_pos_left e (sub_pos.mpr ha.2)]⟩)
  · exact Or.inl ⟨e,by rw [e]⟩
  · exact Or.inr (Or.inr ⟨mul_lt_mul_of_pos_left e ha.1,
      by linarith [mul_lt_mul_of_pos_left e (sub_pos.mpr ha.2)]⟩)

theorem expand_subset {S T : Finset ℤ} (h : S ⊆ T) (f : ℤ → ℝ) :
    ∑ i ∈ S, f i = ∑ i ∈ T, if i ∈ S then f i else 0 := by
  rw [← sum_filter,show T.filter (· ∈ S) = S by ext i; simp [mem_filter,and_iff_right_of_imp (@h i)]]

theorem uniform.few (h : uniform A B) (ha : A.light = {x}) (hb : B.light.Nonempty)
    (hjk : j ≠ k) (hi : inside B hb = {i,j,k}) :
    A.weight x * B.weight i + B.weight j = 1 ∨
    A.weight x * B.weight i + B.weight k = 1 ∨
    A.weight x * B.weight i + (B.weight j + B.weight k) = 1 := by
  have hx : x ∈ A.light := by simp [ha]
  have hl := inside_light (show i ∈ inside B hb by simp [hi])
  obtain ⟨S,_,hs,hn,he⟩ := h.subset_equation ha hb hl
  have hsub : S ⊆ {j,k} := by
    intro v hv
    have := hs hv
    rw [hi,mem_insert] at this
    exact this.resolve_left (fun e ↦ hn (e ▸ hv))
  rw [expand_subset hsub,sum_pair hjk] at he
  have := (fraction_bounds (h.fraction hx) (h.swap.fraction hl)).2.2.2.1
  have := (h.swap.fraction hl).2
  split_ifs at he <;> grind

theorem uniform.forced_inside (h : uniform A B) (ha : A.light = {x}) (hb : B.light.Nonempty) :
    (∃ u ∈ inside B hb, A.weight x = B.weight u) ∨ A.weight x = B.weight (B.light.min' hb) := by
  obtain ⟨j,hj,he⟩ := h.forced ha hb
  by_cases hn : j = B.light.min' hb
  · exact Or.inr (hn ▸ he.symm)
  by_cases hm : j = B.light.max' hb
  · have hA : A.light.Nonempty := ha.symm ▸ singleton_nonempty _
    have h₁ := h.endpoint hA hb true
    have h₂ := h.endpoint hA hb false
    rw [show extreme true A.light hA = x from mem_singleton.mp (ha ▸ extreme_mem ..)] at h₁
    rw [show extreme false A.light hA = x from mem_singleton.mp (ha ▸ extreme_mem ..)] at h₂
    change A.weight x + B.weight (B.light.min' hb) = 1 at h₁
    change A.weight x + B.weight (B.light.max' hb) = 1 at h₂
    rw [hm] at he
    right
    linarith
  exact Or.inl ⟨j,mem_erase.mpr ⟨hm,mem_erase.mpr ⟨hn,hj⟩⟩,he.symm⟩

theorem no_one_five : excludes 1 5 := by
  intro A B h ha hb
  obtain ⟨x,hx⟩ := card_eq_one.mp ha
  have hA : A.light.Nonempty := hx.symm ▸ singleton_nonempty _
  have hB := card_pos.mp (show 0 < B.light.card by omega)
  have := inside_size hB (by omega)
  obtain ⟨i,j,k,hij,hik,hjk,hi⟩ := card_eq_three.mp (show (inside B hB).card = 3 by omega)
  let a := A.weight x
  let b := B.weight (B.light.min' hB)
  have ha' : 0 < a ∧ a < 1 := h.fraction (show x ∈ A.light by simp [hx])
  have hb' : 0 < b ∧ b < 1 := h.swap.fraction (min'_mem _ hB)
  have hc : a+b=1 := by
    have he := h.endpoint hA hB true
    rw [show extreme true A.light hA = x from mem_singleton.mp (hx ▸ extreme_mem ..)] at he
    exact he
  have hq : 4*(a*b) ≤ 1 := by nlinarith [sq_nonneg (a-b),congrArg (fun z : ℝ ↦ z^2) hc]
  have hi' := h.swap.fraction (inside_light (show i ∈ inside B hB by simp [hi]))
  have hj' := h.swap.fraction (inside_light (show j ∈ inside B hB by simp [hi]))
  have hk' := h.swap.fraction (inside_light (show k ∈ inside B hB by simp [hi]))
  apply forbid3 a b (a*b) (B.weight i) (B.weight j) (B.weight k)
    (a*B.weight i) (a*B.weight j) (a*B.weight k) ha' hc hq
    (fraction_bounds ha' hb') (fraction_bounds ha' hi')
    (fraction_bounds ha' hj') (fraction_bounds ha' hk')
    (fraction_order ha' _ _) (fraction_order ha' _ _) (fraction_order ha' _ _)
    (fraction_order ha' _ _) (fraction_order ha' _ _)
    (h.few hx hB hjk hi)
    (h.few hx hB hik (by rw [hi,insert_comm i j]))
    (h.few hx hB hij (by rw [hi,pair_comm j k,insert_comm i k]))
  · obtain ⟨S,_,hs,_,he⟩ := h.subset_equation hx hB (min'_mem _ hB)
    rw [expand_subset hs,hi,sum_insert (by simp [hij,hik]),sum_pair hjk] at he
    change a*b + _ = 1 at he
    have := (fraction_bounds ha' hb').2.2.2.1
    split_ifs at he <;> grind
  · rcases h.forced_inside hx hB with ⟨u,hu,e⟩|e
    · left
      rw [hi,mem_insert,mem_insert,mem_singleton] at hu
      change a = B.weight u at e
      have he : a*B.weight u = a-a*b := by rw [← e];linarith [congrArg (a * ·) hc]
      rcases hu with rfl|rfl|rfl <;> tauto
    · right
      change a = b at e
      have he : 2*a = 1 := by linarith
      exact ⟨e,by linarith [congrArg (a * ·) he,congrArg (a * ·) e],
        by rw [← mul_assoc,he,one_mul],by rw [← mul_assoc,he,one_mul],by rw [← mul_assoc,he,one_mul]⟩

end Letac
