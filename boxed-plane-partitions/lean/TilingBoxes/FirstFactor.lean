module

public import TilingBoxes.WeightedIdeal

@[expose] public section
noncomputable section
namespace TilingBoxes
open Polynomial Finset

/-- Product for the j-th invariant factor in increasing order, numbered from one. -/
def smithProduct (a b c j : ℕ) : ℤ[X] :=
  ∏ d ∈ (Icc 1 (a+b+c)).filter (fun d ↦ a+1-j ≤ level a b c d), cyclotomic d ℤ

private theorem full_level {a b c d : ℕ} (ha : 0 < a) (hd : 0 < d) :
    a ≤ level a b c d ↔ d ≤ b%d+c%d ∧ a+b%d ≤ d ∧ a+c%d ≤ d := by
  have hb := Nat.mod_lt b hd
  have hc := Nat.mod_lt c hd
  have hm := Nat.mod_lt a hd
  by_cases h : a < d
  · simp only [level,Nat.mod_eq_of_lt h,le_min_iff]
    omega
  · simp only [level,le_min_iff]
    omega

private theorem offset_rem {x d k : ℕ} (hx : d ∣ x) (hl : x ≤ k) (hu : k < x + d) :
    k%d = k-x := by
  calc
    _ = (x + (k-x))%d := by rw [Nat.add_sub_of_le hl]
    _ = k-x := by
      rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd hx,zero_add,Nat.mod_mod,
        Nat.mod_eq_of_lt (show k-x < d by omega)]

private theorem full_carry {a b c d : ℕ} (ha : 0 < a) (hd : 0 < d) :
    (∀ k ∈ Icc (b+1-a) (min (b+a-1) (b+c)), ¬Good (b+c) k d) ↔ a ≤ level a b c d := by
  rw [full_level ha hd]
  have hb := Nat.mod_lt b hd
  have hc := Nat.mod_lt c hd
  have hbc := Nat.mod_le c d
  let x := d*(b/d)
  have hx : x + b%d = b := Nat.div_add_mod b d
  have hdx : d ∣ x := dvd_mul_right ..
  simp only [mem_Icc,Good,not_le]
  by_cases h : d ≤ b%d+c%d
  · have hr : (b+c)%d = b%d+c%d-d := by
      rw [Nat.add_mod,Nat.mod_eq_sub_mod h,Nat.mod_eq_of_lt (by omega : b%d+c%d-d < d)]
    rw [hr]
    constructor
    · intro hall
      refine ⟨h,?_,?_⟩
      · by_contra! hh
        have hz := hall (x+d) (by omega)
        rw [Nat.mod_eq_zero_of_dvd (dvd_add hdx (dvd_refl d))] at hz
        omega
      · by_contra! hh
        have hz := hall (x+(b%d+c%d-d)) (by omega)
        rw [offset_rem (k := x+(b%d+c%d-d)) hdx (by omega) (by omega)] at hz
        omega
    · rintro ⟨_,hy,hz⟩ k hk
      rw [offset_rem (k := k) hdx (by omega) (by omega)]
      omega
  · have hr : (b+c)%d = b%d+c%d := by
      rw [Nat.add_mod,Nat.mod_eq_of_lt (lt_of_not_ge h)]
    rw [hr]
    constructor
    · intro hall
      have := hall b (by omega)
      omega
    · tauto

theorem first_common {a : ℕ} (ha : 0 < a) (b c : ℕ) :
    commonProduct (b+c) (b+1-a) (min (b+a-1) (b+c)) = smithProduct a b c 1 := by
  have he : commonFactors (b+c) (b+1-a) (min (b+a-1) (b+c)) =
      (Icc 1 (a+b+c)).filter (fun d ↦ a+1-1 ≤ level a b c d) := by
    ext d
    simp only [commonFactors,mem_filter,mem_Icc,Nat.add_sub_cancel]
    by_cases hd : 0 < d
    · have h := full_carry (b := b) (c := c) ha hd
      simp only [mem_Icc] at h
      rw [h]
      have hb := Nat.mod_le b d
      have hc := Nat.mod_le c d
      rw [full_level ha hd]
      omega
    · omega
  rw [commonProduct,he,smithProduct]

/-- Over the integral Laurent ring the entries generate exactly the first factor ideal. -/
theorem weighted_first_ideal {a : ℕ} (ha : 0 < a) (b c : ℕ) :
    Ideal.span (Set.range fun z : Fin a × Fin a ↦ toLaurent (weightedEntry a b c z.1 z.2)) =
      Ideal.span ({toLaurent (smithProduct a b c 1)} : Set (LaurentPolynomial ℤ)) := by
  rw [weighted_ideal_map toLaurent (by rw [toLaurent_X]; exact LaurentPolynomial.isUnit_T _) ha,
    first_common ha]

theorem ordinary_first_ideal {a : ℕ} (ha : 0 < a) (b c : ℕ) :
    Ideal.span (Set.range fun z : Fin a × Fin a ↦ column a b c z.1 z.2) =
      Ideal.span ({eval 1 (smithProduct a b c 1)} : Set ℤ) := by
  rw [carlitz_entry_ideal ha,first_common ha]

end TilingBoxes
