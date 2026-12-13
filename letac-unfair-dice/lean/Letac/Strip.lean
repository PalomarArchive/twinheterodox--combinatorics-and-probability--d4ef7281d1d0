module

public import Letac.Contraction

@[expose] public section
noncomputable section
namespace Letac.Counts
open Finset
variable {A B : Die} {x X y Y : ℤ}

theorem equal_on_four {S : Finset ℤ} {b : ℤ → ℝ} {a : ℝ} (ha : 0 < a ∧ a < 1)
    (hs : S.card = 4) {l : ℕ} (hl : 1 ≤ l ∧ l ≤ 3)
    (h : ∀ i ∈ S, ∃ T ⊆ S.erase i, T.card = l ∧ a*b i + ∑ j ∈ T, b j = 1) :
    ∀ i ∈ S, ∀ j ∈ S, b i = b j := by
  rcases (show l = 1 ∨ l = 2 ∨ l = 3 by omega) with rfl|rfl|rfl
  · refine constant (t := a) (C := 1) ha ?_
    intro i hi
    obtain ⟨T,hT,ht,he⟩ := h i hi
    obtain ⟨j,hj⟩ := card_eq_one.mp ht
    rw [hj,sum_singleton] at he
    exact ⟨j,(mem_erase.mp (hT (by simp [hj]))).2,by linarith⟩
  · exact two_of_four ha hs h
  · have aux (i : ℤ) (hi : i ∈ S) : (1-a)*b i = ∑ j ∈ S, b j - 1 := by
      obtain ⟨T,hT,ht,he⟩ := h i hi
      have heq := eq_of_subset_of_card_le hT (by rw [card_erase_of_mem hi,ht,hs])
      rw [heq] at he
      linarith only [he,add_sum_erase S b hi]
    exact fun i hi j hj ↦ mul_left_cancel₀ (sub_pos.mpr ha.2).ne'
      ((aux i hi).trans (aux j hj).symm)

/-- On the four opposite labels away from one endpoint, a fixed number of
unit partners and no other contributions would force constant weights. -/
theorem no_strip (h : uniform A B) (hd : distinctTotals A.light B.light)
    (hx : x ≠ X) (ha : A.light = {x,X}) (hb : B.light.card = 5)
    (hy : y ∈ B.light) (hY : Y ∈ B.light.erase y)
    (left : A.weight x + B.weight y = 1) (right : A.weight X + B.weight Y = 1)
    {l : ℕ} (hl : 1 ≤ l ∧ l ≤ 3)
    (rows : ∀ i ∈ B.light.erase y, ∃ T ⊆ (B.light.erase y).erase i,
      T.card = l ∧ A.weight x * B.weight i + ∑ j ∈ T, B.weight j = 1) : False := by
  have hx' : x ∈ A.light := by simp [ha]
  have hX : X ∈ A.light := by simp [ha]
  have ha' := h.fraction hx'
  have hb' := h.swap.fraction (mem_erase.mp hY).2
  have hs : (B.light.erase y).card = 4 := by rw [card_erase_of_mem hy,hb]
  have hh := equal_on_four ha' hs hl rows
  have he : A.weight x * B.weight Y + l * B.weight Y = 1 := by
    obtain ⟨T,hT,ht,he⟩ := rows Y hY
    have he' : ∑ i ∈ T, B.weight i = ∑ _i ∈ T, B.weight Y :=
      sum_congr rfl fun i hi ↦ hh i (mem_erase.mp (hT hi)).2 Y hY
    rwa [he',sum_const,nsmul_eq_mul,ht] at he
  have hn : x+y-X ∉ B.light := by
    intro hj
    have hp : (x,y) ∈ A.light ×ˢ B.light := mem_product.mpr ⟨hx',hy⟩
    have hq : (X,x+y-X) ∈ A.light ×ˢ B.light := mem_product.mpr ⟨hX,hj⟩
    exact hx (congrArg Prod.fst (hd hp hq (show x+y = X+(x+y-X) by omega)))
  let U := (B.light.erase y).filter (fun i ↦ A.indicator (x+y-i) = 1)
  have hu : ∑ i ∈ B.light.erase y, A.indicator (x+y-i) * B.weight i =
      U.card * B.weight Y := by
    calc
      _ = ∑ i ∈ B.light.erase y, if A.indicator (x+y-i) = 1 then B.weight Y else 0 := by
        refine sum_congr rfl fun i hi ↦ ?_
        rcases A.indicator_cases (x+y-i) with e|e <;> simp [e,hh i hi Y hY]
      _ = _ := by rw [← sum_filter,sum_const,nsmul_eq_mul]
  have hq := h.product_row hx' hy
  rw [h.expand,ha,sum_pair hx,show x+y-x=y by omega,Die.coeff_light hy,
    h.swap.coeff _ hn,← add_sum_erase _ _ hy,hu,show x+y-y=x by omega,
    Die.indicator_light hx',zero_mul,zero_add] at hq
  rw [show B.weight y = 1-A.weight x by linarith only [left],
    show A.weight X = 1-B.weight Y by linarith only [right],mul_comm (1-B.weight Y)] at hq
  obtain ⟨hl',he'⟩ := endpoint_count ha' hb'.1 hl (B.indicator_cases _) he hq
  apply monochrome h ⟨x,hx'⟩ ⟨y,hy⟩ _ _ hd hl' he
  · intro i hi
    rw [ha,mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl <;> linarith
  · intro i hi
    by_cases e : i=y
    · rw [e];linarith
    · exact hh i (mem_erase.mpr ⟨e,hi⟩) Y hY

end Letac.Counts

