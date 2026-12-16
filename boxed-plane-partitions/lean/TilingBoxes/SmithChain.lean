module

public import TilingBoxes.FirstFactor

@[expose] public section
noncomputable section
namespace TilingBoxes
open Polynomial Finset

theorem smith_chain (a b c : ℕ) {i j : ℕ} (h : i ≤ j) :
    smithProduct a b c i ∣ smithProduct a b c j := by
  unfold smithProduct
  apply prod_dvd_prod_of_subset
  intro d hd
  obtain ⟨hd,h₁⟩ := mem_filter.mp hd
  exact mem_filter.mpr ⟨hd,le_trans (Nat.sub_le_sub_left h _) h₁⟩

theorem smith_volume (a b c : ℕ) :
    (∏ j ∈ Icc 1 a, smithProduct a b c j) = volume a b c := by
  simp only [smithProduct,prod_filter,volume]
  rw [prod_comm]
  refine prod_congr rfl fun d _ ↦ ?_
  have he : level a b c d ≤ a := by
    simp only [level,min_le_iff]
    exact Or.inl (Or.inl (Or.inl (Nat.mod_le a d)))
  have hs : (Icc 1 a).filter (fun j ↦ a+1-j ≤ level a b c d) =
      Icc (a+1-level a b c d) a := by
    ext j
    simp only [mem_filter,mem_Icc]
    omega
  rw [← prod_filter,hs,prod_const,Nat.card_Icc,Nat.sub_sub_self (by omega)]

end TilingBoxes
