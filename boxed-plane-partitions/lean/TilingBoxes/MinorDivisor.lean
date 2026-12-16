module

public import TilingBoxes.MinorBlock
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.RingTheory.Coprime.Lemmas

@[expose] public section
noncomputable section
namespace TilingBoxes
open Polynomial Finset Matrix

theorem cyclo_rel {i j : ℕ} (hi : 0 < i) (hj : 0 < j) (hne : i ≠ j) :
    IsRelPrime (cyclotomic i ℤ) (cyclotomic j ℤ) := by
  rw [(cyclotomic.irreducible hi).isRelPrime_iff_not_dvd]
  intro h
  exact hne (cyclotomic_injective (eq_of_monic_of_associated
    (cyclotomic.monic i ℤ) (cyclotomic.monic j ℤ)
    (Irreducible.associated_of_dvd (cyclotomic.irreducible hi) (cyclotomic.irreducible hj) h)))

theorem cyclo_X_rel {d : ℕ} (hd : 0 < d) : IsRelPrime (cyclotomic d ℤ) X := by
  apply IsRelPrime.symm
  rw [irreducible_X.isRelPrime_iff_not_dvd,X_dvd_iff]
  by_cases h : d = 1
  · simp [h]
  · rw [cyclotomic_coeff_zero ℤ (by omega : 1 < d)]
    exact one_ne_zero

theorem clearing_at_most_one (a b c d : ℕ) (hd : 0 < d) :
    ∃ z : ℤ[X], IsRelPrime (cyclotomic d ℤ) z ∧ clearing a b c ∣ cyclotomic d ℤ * z := by
  let I := Icc 1 (a+b+c-1)
  let p := fun i ↦ cyclotomic i ℤ
  refine ⟨X^((c+b)*(a+b+c)) * ∏ i ∈ I.erase d, p i,?_,?_⟩
  · refine IsRelPrime.mul_right (cyclo_X_rel hd).pow_right (IsRelPrime.prod_right ?_)
    intro i hi
    exact cyclo_rel hd (mem_Icc.mp (mem_erase.mp hi).2).1 (Ne.symm (mem_erase.mp hi).1)
  · rw [clearing,mul_left_comm (cyclotomic d ℤ)]
    apply mul_dvd_mul_left
    have h : periodProduct (a+b+c-1) ∣ ∏ i ∈ I, p i := by
      unfold periodProduct
      apply prod_dvd_prod_of_dvd
      intro i _
      unfold p
      split <;> simp
    refine h.trans ?_
    change _ ∣ p d * _
    by_cases hmem : d ∈ I
    · rw [mul_prod_erase _ _ hmem]
    · rw [erase_eq_of_notMem hmem]
      exact dvd_mul_left _ _

theorem strip_power {p f z : ℤ[X]} {l m : ℕ} (hp : p ≠ 0)
    (hf : ∃ t, IsRelPrime p t ∧ f ∣ p * t) (h : p ^ l ∣ z * f ^ m) : p^(l-m) ∣ z := by
  obtain ⟨t,ht,hd⟩ := hf
  have h₀ := h.trans (mul_dvd_mul_left z (pow_dvd_pow_of_dvd hd m))
  rw [mul_pow,← mul_assoc] at h₀
  have h₁ := ht.pow.dvd_of_dvd_mul_right h₀
  by_cases hml : m ≤ l
  · apply (mul_dvd_mul_iff_right (pow_ne_zero m hp)).mp
    rw [← pow_add,Nat.sub_add_cancel hml]
    exact h₁
  · simp [Nat.sub_eq_zero_of_le (le_of_not_ge hml)]

/-- Predicted k-th determinantal divisor, with truncated subtraction in the exponent. -/
def minorProduct (a b c k : ℕ) : ℤ[X] :=
  ∏ d ∈ Icc 1 (a+b+c), (cyclotomic d ℤ)^(level a b c d - (a-k))

theorem polynomial_minors {a k : ℕ} (b c : ℕ) (u v : Fin k ↪ Fin a) :
    minorProduct a b c k ∣ ((carlitz a b c).submatrix u v).det := by
  obtain ⟨B,hB⟩ := carlitz_clearing a b c
  have h := cleared_minors _ B _ hB u v
  rw [carlitz_det] at h
  unfold minorProduct
  apply prod_dvd_of_isRelPrime
  · intro i hi j hj hij
    exact (cyclo_rel (mem_Icc.mp hi).1 (mem_Icc.mp hj).1 hij).pow
  · intro d hd
    apply strip_power (cyclotomic_ne_zero d ℤ) (clearing_at_most_one a b c d (mem_Icc.mp hd).1)
    exact dvd_trans (dvd_prod_of_mem (fun t ↦ cyclotomic t ℤ ^ level a b c t) hd)
      (dvd_trans (dvd_mul_left _ _) h)

end TilingBoxes
