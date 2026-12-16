module

public import TilingBoxes.IntervalAtOne
public import TilingBoxes.Presentation

@[expose] public section
noncomputable section
namespace TilingBoxes
open Polynomial Finset

private theorem column_choose (a b c : ℕ) (j i : Fin a) (h : i.val ≤ b + j.val) :
    column a b c j i = (-1:ℤ) ^ (b+c-(b+j.val-i.val)) *
      ((b+c).choose (b+j.val-i.val):ℤ) := by
  have hx : (X - 1 : ℤ[X]) = X + C (-1:ℤ) := by simp [sub_eq_add_neg]
  rw [column, coeff_mul_X_pow', ite_eq_left h, hx, coeff_X_add_C_pow]

/-- The first determinantal ideal of the signed integer Carlitz matrix. -/
theorem carlitz_entry_ideal {a : ℕ} (ha : 0 < a) (b c : ℕ) :
    Ideal.span (Set.range fun z : Fin a × Fin a ↦ column a b c z.1 z.2) =
      Ideal.span ({eval 1 (commonProduct (b+c) (b+1-a) (min (b+a-1) (b+c)))} : Set ℤ) := by
  rw [← interval_integer_ideal (b+c) (show b+1-a ≤ min (b+a-1) (b+c) by omega)
    (min_le_right _ _)]
  apply le_antisymm
  · refine Ideal.span_le.mpr ?_
    rintro _ ⟨⟨j,i⟩,rfl⟩
    change column a b c j i ∈ _
    by_cases h : i.val ≤ b+j.val
    · rw [column_choose _ _ _ _ _ h]
      by_cases hk : b+j.val-i.val ≤ b+c
      · exact Ideal.mul_mem_left _ _ (Ideal.subset_span
          ⟨b+j.val-i.val,mem_Icc.mpr (by omega),rfl⟩)
      · rw [Nat.choose_eq_zero_of_lt (by omega : b+c < b+j.val-i.val),Nat.cast_zero,mul_zero]
        exact zero_mem _
    · rw [column,coeff_mul_X_pow',ite_eq_right h]
      exact zero_mem _
  · refine Ideal.span_le.mpr ?_
    rintro _ ⟨k,hk,rfl⟩
    obtain ⟨hl,hu⟩ := mem_Icc.mp hk
    let j : Fin a := ⟨k-b,by omega⟩
    let i : Fin a := ⟨b-k,by omega⟩
    have hi : i.val ≤ b+j.val := by dsimp [i,j]; omega
    have he : b+j.val-i.val = k := by dsimp [i,j]; omega
    have hmem : column a b c j i ∈
        Ideal.span (Set.range fun z : Fin a × Fin a ↦ column a b c z.1 z.2) :=
      Ideal.subset_span ⟨(j,i),rfl⟩
    rw [column_choose _ _ _ _ _ hi,he] at hmem
    have hmul := Ideal.mul_mem_left _ ((-1:ℤ) ^ (b+c-k)) hmem
    rw [← mul_assoc,← mul_pow,neg_one_mul,neg_neg,one_pow,one_mul] at hmul
    exact hmul

end TilingBoxes
