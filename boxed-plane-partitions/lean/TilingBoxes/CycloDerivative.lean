module

public import TilingBoxes.MinorDerivative
public import Mathlib.FieldTheory.Separable

@[expose] public section
noncomputable section
namespace TilingBoxes
open Polynomial Finset Matrix

/-- Membership of the polynomial and its derivative forces membership of the second polynomial. -/
def Forces (p q : ℚ[X]) : Prop :=
  ∀ I : Ideal (ℚ[X]), p ∈ I → derivative p ∈ I → q ∈ I

theorem Forces.pair {p q : ℚ[X]} (h : Forces p q) :
    ∃ s t, s * p + t * derivative p = q := by
  apply Ideal.mem_span_pair.mp
  apply h
  · exact Ideal.subset_span (by simp)
  · exact Ideal.subset_span (by simp)

private theorem force_left {p q f : ℚ[X]} (h : Forces p f) (hc : IsCoprime p q)
    (I : Ideal (ℚ[X])) (ha : p * q ∈ I) (hb : derivative (p * q) ∈ I) : f * q ∈ I := by
  obtain ⟨r,s,hrs⟩ := hc
  obtain ⟨u,v,huv⟩ := h.pair
  have he : f*q = (u + v*r*derivative p - v*s*derivative q) * (p*q)
      + (v*s*q) * derivative (p*q) := by
    rw [derivative_mul,← huv]
    calc
      _ = u*p*q + v*derivative p*q * (r*p+s*q) := by rw [hrs];ring
      _ = _ := by ring
  rw [he]
  exact add_mem (Ideal.mul_mem_left _ _ ha) (Ideal.mul_mem_left _ _ hb)

theorem Forces.mul {p q f g : ℚ[X]} (hp : Forces p f) (hq : Forces q g)
    (hc : IsCoprime p q) : Forces (p*q) (f*g) := by
  intro I ha hb
  have h₁ := force_left hp hc I ha hb
  have h₂ := force_left hq hc.symm I (by rwa [mul_comm]) (by rwa [mul_comm])
  obtain ⟨r,s,hrs⟩ := hc
  have he : f*g = (s*g)*(f*q) + (r*f)*(g*p) := by
    calc
      _ = f*g*(r*p+s*q) := by rw [hrs,mul_one]
      _ = _ := by ring
  rw [he]
  exact add_mem (Ideal.mul_mem_left _ _ h₁) (Ideal.mul_mem_left _ _ h₂)

theorem force_power (n : ℕ) {p : ℚ[X]} (hp : Irreducible p) : Forces (p^n) (p^(n-1)) := by
  cases n with
  | zero => exact fun _ h _ ↦ h
  | succ n =>
    intro I ha hb
    have hcop : IsCoprime p (derivative p) := hp.separable
    obtain ⟨r,s,h⟩ := hcop
    rw [derivative_pow,Nat.add_sub_cancel] at hb
    have hne : (↑(n+1) : ℚ) ≠ 0 := by positivity
    have he : p^(n+1-1) = r*p^(n+1) +
        (s*C (↑(n+1) : ℚ)⁻¹)*(C (↑(n+1) : ℚ)*p^n*derivative p) := by
      rw [Nat.add_sub_cancel,pow_succ]
      calc
        _ = p^n * (r*p+s*derivative p) := by rw [h,mul_one]
        _ = r*(p^n*p) + s*(C (↑(n+1) : ℚ)⁻¹ * C (↑(n+1) : ℚ))*(p^n*derivative p) := by
          rw [← map_mul,inv_mul_cancel₀ hne,map_one];ring
        _ = _ := by ring
    rw [he]
    exact add_mem (Ideal.mul_mem_left _ _ ha) (Ideal.mul_mem_left _ _ hb)

theorem force_cyclo (s : Finset ℕ) (f : ℕ → ℕ) (hs : ∀ i ∈ s, 0 < i) :
    Forces (∏ d ∈ s, (cyclotomic d ℚ)^(f d))
      (∏ d ∈ s, (cyclotomic d ℚ)^(f d-1)) := by
  induction s using Finset.induction_on with
  | empty => exact fun _ h _ ↦ by simpa using h
  | @insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi]
    apply (force_power (f i) (cyclotomic.irreducible_rat (hs i (mem_insert_self ..)))).mul
      (ih (fun j hj ↦ hs j (mem_insert_of_mem hj)))
    refine IsCoprime.prod_right fun j hj ↦ ?_
    exact (cyclotomic.isCoprime_rat (show i ≠ j by rintro rfl;contradiction)).pow

end TilingBoxes
