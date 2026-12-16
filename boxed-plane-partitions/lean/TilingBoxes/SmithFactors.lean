module

public import TilingBoxes.RationalMinors
public import TilingBoxes.Minimum

@[expose] public section
noncomputable section
namespace TilingBoxes
open Polynomial Finset Matrix

theorem level_upper (a b c d : ℕ) : level a b c d ≤ min a (min b c) := by
  have := Nat.mod_le a d
  have := Nat.mod_le b d
  have := Nat.mod_le c d
  simp only [level]
  omega

theorem prefix_product {a k : ℕ} (b c : ℕ) (hk : k ≤ a) :
    (∏ j ∈ Icc 1 k, smithProduct a b c j) = minorProduct a b c k := by
  simp only [smithProduct,prod_filter,minorProduct]
  rw [prod_comm]
  refine prod_congr rfl fun d _ ↦ ?_
  have he := level_upper a b c d
  have hs : (Icc 1 k).filter (fun j ↦ a+1-j ≤ level a b c d) =
      Icc (a+1-level a b c d) k := by
    ext j
    simp only [mem_filter,mem_Icc]
    omega
  rw [← prod_filter,hs,prod_const,Nat.card_Icc]
  congr 1
  omega

/-- The Smith invariant factors over the rational Laurent ring, characterized
by the divisibility chain and every determinantal ideal. -/
theorem weighted_smith (a b c : ℕ) :
    (∀ i j : ℕ, i ≤ j → laurentMap (smithProduct a b c i) ∣ laurentMap (smithProduct a b c j)) ∧
    ∀ k : ℕ, k ≤ a → minorIdeal ((carlitz a b c).map laurentMap) k =
      Ideal.span ({∏ j ∈ Icc 1 k, laurentMap (smithProduct a b c j)} : Set (LaurentPolynomial ℚ)) := by
  refine ⟨fun _ _ h ↦ map_dvd _ (smith_chain a b c h),fun k hk ↦ ?_⟩
  rw [laurent_minors b c hk,← prefix_product b c hk,map_prod]

theorem level_peak {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ∃ d ∈ Icc 1 (a+b+c), level a b c d = min a (min b c) := by
  let x := min a (min b c)
  let y := max (min a b) (min (max a b) c)
  let z := max a (max b c)
  have hxyz : 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x+y+z = a+b+c := by unfold x y z;omega
  refine ⟨y+z,mem_Icc.mpr (by omega),?_⟩
  rw [← level_sort]
  change level x y z (y+z) = x
  simp only [level,Nat.mod_eq_of_lt (show x < y+z by omega),
    Nat.mod_eq_of_lt (show y < y+z by omega),Nat.mod_eq_of_lt (show z < y+z by omega)]
  omega

theorem notUnit_laurent_cyclo {d : ℕ} (hd : 0 < d) :
    ¬ IsUnit (laurentMap (cyclotomic d ℤ)) := by
  rw [laurentMap,RingHom.comp_apply,rationalPoly,coe_mapRingHom,map_cyclotomic_int,
    ← LaurentPolynomial.algebraMap_eq_toLaurent,
    IsLocalization.algebraMap_isUnit_iff (Submonoid.powers (X:ℚ[X]))]
  rintro ⟨_,⟨n,rfl⟩,h⟩
  have hdvd := (cyclotomic.irreducible_rat hd).prime.dvd_of_dvd_pow h
  have he := eq_of_monic_of_associated (cyclotomic.monic d ℚ) monic_X
    (Irreducible.associated_of_dvd (cyclotomic.irreducible_rat hd) irreducible_X hdvd)
  have hz := congrArg (fun p : ℚ[X] ↦ p.coeff 0) he
  by_cases h₁ : d = 1
  · simp [h₁] at hz
  · simp only [cyclotomic_coeff_zero ℚ (by omega : 1 < d),coeff_X_zero] at hz
    exact one_ne_zero hz

theorem smith_nonunits {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ∀ j ∈ Icc 1 a, ¬ IsUnit (laurentMap (smithProduct a b c j)) ↔
      a - min a (min b c) < j := by
  intro j hj
  constructor
  · intro h
    by_contra! hh
    have he : (Icc 1 (a+b+c)).filter (fun d ↦ a+1-j ≤ level a b c d) = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro d _
      have := level_upper a b c d
      omega
    apply h
    rw [smithProduct,he,prod_empty,map_one]
    exact isUnit_one
  · intro h hu
    obtain ⟨d,hd,he⟩ := level_peak ha hb hc
    apply notUnit_laurent_cyclo (mem_Icc.mp hd).1
    apply isUnit_of_dvd_unit _ hu
    apply _root_.map_dvd
    unfold smithProduct
    exact dvd_prod_of_mem (fun t ↦ cyclotomic t ℤ) (mem_filter.mpr ⟨hd,by omega⟩)

end TilingBoxes
