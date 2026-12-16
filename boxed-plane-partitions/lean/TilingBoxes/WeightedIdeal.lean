module

public import TilingBoxes.Weighted
public import Mathlib.Algebra.Polynomial.Laurent

@[expose] public section
noncomputable section
namespace TilingBoxes
open Polynomial Finset

/-- The row and column indices give the signed difference b + j − i. -/
def weightedEntry (a b c : ℕ) (i j : Fin a) : ℤ[X] :=
  if i.val ≤ b+j.val then weighted (b+c) (b+j.val-i.val) else 0

theorem weighted_ideal_map {R : Type*} [CommRing R] (f : ℤ[X] →+* R) (hf : IsUnit (f X))
    {a : ℕ} (ha : 0 < a) (b c : ℕ) :
    Ideal.span (Set.range fun z : Fin a × Fin a ↦ f (weightedEntry a b c z.1 z.2)) =
      Ideal.span ({f (commonProduct (b+c) (b+1-a) (min (b+a-1) (b+c)))} : Set R) := by
  have h := congrArg (Ideal.map f) (interval_ideal (b+c)
    (show b+1-a ≤ min (b+a-1) (b+c) by omega))
  rw [Ideal.map_span,Ideal.map_span,Set.image_image,Set.image_singleton] at h
  rw [← h]
  apply le_antisymm
  · refine Ideal.span_le.mpr ?_
    rintro _ ⟨⟨i,j⟩,rfl⟩
    change f (weightedEntry a b c i j) ∈ _
    unfold weightedEntry
    split
    · by_cases hk : b+j.val-i.val ≤ b+c
      · rw [weighted_gaussian _ _ hk,map_mul]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span
          ⟨b+j.val-i.val,mem_Icc.mpr (by omega),rfl⟩)
      · rw [weighted_above (by omega),map_zero]
        exact zero_mem _
    · rw [map_zero]
      exact zero_mem _
  · refine Ideal.span_le.mpr ?_
    rintro _ ⟨k,hk,rfl⟩
    obtain ⟨hl,hu⟩ := mem_Icc.mp hk
    let j : Fin a := ⟨k-b,by omega⟩
    let i : Fin a := ⟨b-k,by omega⟩
    have hi : i.val ≤ b+j.val := by dsimp [i,j]; omega
    have he : b+j.val-i.val = k := by dsimp [i,j]; omega
    have hmem : f (weightedEntry a b c i j) ∈
        Ideal.span (Set.range fun z : Fin a × Fin a ↦ f (weightedEntry a b c z.1 z.2)) :=
      Ideal.subset_span ⟨(i,j),rfl⟩
    rw [weightedEntry,ite_eq_left hi,he,weighted_gaussian _ _ (by omega),map_mul,map_pow,
      Ideal.unit_mul_mem_iff_mem _ (hf.pow _)] at hmem
    exact hmem

end TilingBoxes
