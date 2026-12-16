module

public import TilingBoxes.CycloDerivative

@[expose] public section
noncomputable section
namespace TilingBoxes
open Polynomial Finset Matrix

def rationalPoly : ℤ[X] →+* ℚ[X] := mapRingHom (Int.castRingHom ℚ)

theorem rational_X : rationalPoly X = X := by
  exact map_X _

theorem rational_minor (a b c k : ℕ) :
    rationalPoly (minorProduct a b c k) =
      ∏ d ∈ Icc 1 (a+b+c), (cyclotomic d ℚ)^(level a b c d - (a-k)) := by
  rw [minorProduct,map_prod]
  exact prod_congr rfl fun d _ ↦ by
    rw [map_pow,rationalPoly,coe_mapRingHom,map_cyclotomic_int]

theorem force_step {a k : ℕ} (b c M : ℕ) (hk : k < a) :
    Forces (X^M * rationalPoly (minorProduct a b c (k+1)))
      (X^M * rationalPoly (minorProduct a b c k)) := by
  rw [rational_minor,rational_minor]
  have he (d : ℕ) : level a b c d - (a-k) = level a b c d - (a-(k+1)) - 1 := by omega
  have hX : Forces ((X:ℚ[X])^M) (X^M) := fun _ h _ ↦ h
  simp_rw [he]
  apply hX.mul (force_cyclo _ _ (fun i hi ↦ (mem_Icc.mp hi).1))
  refine IsCoprime.prod_right fun d hd ↦ IsCoprime.pow ?_
  rw [irreducible_X.coprime_iff_not_dvd,X_dvd_iff]
  have hd' := (mem_Icc.mp hd).1
  by_cases h : d = 1
  · simp [h]
  · rw [cyclotomic_coeff_zero ℚ (by omega : 1 < d)]
    exact one_ne_zero

/-- Over the rationals a single power of q clears the polynomial in every determinantal ideal. -/
theorem rational_minors {a k : ℕ} (b c : ℕ) (hk : k ≤ a) :
    X^(a*b.choose 2) * rationalPoly (minorProduct a b c k) ∈
      minorIdeal ((carlitz a b c).map rationalPoly) k := by
  induction hk using Nat.decreasingInduction with
  | self =>
    have hv : minorProduct a b c a = volume a b c := by simp [minorProduct,volume]
    rw [hv,← rational_X,← map_pow,← map_mul,← carlitz_det,RingHom.map_det]
    exact Ideal.subset_span ⟨(Function.Embedding.refl _,Function.Embedding.refl _),rfl⟩
  | of_succ k hk ih =>
    obtain ⟨h₁,h₂⟩ := minor_derivative _ ih
    exact force_step b c _ hk _ h₁ h₂

theorem minorIdeal_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {a : ℕ} (A : Matrix (Fin a) (Fin a) R) (k : ℕ) :
    Ideal.map f (minorIdeal A k) = minorIdeal (A.map f) k := by
  rw [minorIdeal,Ideal.map_span,← Set.range_comp,minorIdeal]
  simp only [Function.comp_def,RingHom.map_det_submatrix]

def laurentMap : ℤ[X] →+* LaurentPolynomial ℚ := Polynomial.toLaurent.comp rationalPoly

theorem laurent_minors {a k : ℕ} (b c : ℕ) (hk : k ≤ a) :
    minorIdeal ((carlitz a b c).map laurentMap) k =
      Ideal.span ({laurentMap (minorProduct a b c k)} : Set (LaurentPolynomial ℚ)) := by
  apply le_antisymm
  · rw [← minorIdeal_map,minorIdeal,Ideal.map_span,← Set.range_comp]
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨⟨u,v⟩,rfl⟩
    exact Ideal.mem_span_singleton.mpr (map_dvd laurentMap (polynomial_minors b c u v))
  · rw [Ideal.span_singleton_le_iff_mem]
    have h := Ideal.mem_map_of_mem (Polynomial.toLaurent : ℚ[X] →+* LaurentPolynomial ℚ)
      (rational_minors b c hk)
    rw [map_mul,map_pow,toLaurent_X,Ideal.unit_mul_mem_iff_mem _ ((LaurentPolynomial.isUnit_T _).pow _),
      minorIdeal_map] at h
    exact h

end TilingBoxes
