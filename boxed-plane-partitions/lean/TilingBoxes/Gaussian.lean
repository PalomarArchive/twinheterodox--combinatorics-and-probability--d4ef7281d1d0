module

public import TilingBoxes.Volume
public import TilingBoxes.IntervalIdeal

@[expose] public section
noncomputable section
namespace TilingBoxes
open Polynomial Finset

private theorem carry_floor (a b : ℕ) {d : ℕ} (hd : 0 < d) :
    (a+b)/d = (if ¬Good (a+b) a d then 1 else 0) + a/d + b/d := by
  rw [Nat.add_div hd]
  have ha := Nat.mod_lt a hd
  have hb := Nat.mod_lt b hd
  have hgood : Good (a+b) a d ↔ a%d+b%d < d := by
    unfold Good
    rw [Nat.add_mod]
    by_cases h : d ≤ a%d+b%d
    · rw [Nat.mod_eq_sub_mod h,Nat.mod_eq_of_lt (show a%d+b%d-d < d by omega)]
      omega
    · rw [Nat.mod_eq_of_lt (lt_of_not_ge h)]
      omega
  by_cases h : d ≤ a%d+b%d
  · rw [ite_eq_left h,ite_eq_left (mt hgood.mp (not_lt.mpr h))]
    omega
  · rw [ite_eq_right h,ite_eq_right (not_not.mpr (hgood.mpr (lt_of_not_ge h)))]
    omega

def qFactorial (n : ℕ) : ℤ[X] := ∏ j ∈ range n, (X^(j+1)-1)

/-- The carry product is the Gaussian binomial, with denominators cleared. -/
theorem gaussian_factorial (N k : ℕ) (hk : k ≤ N) :
    gaussian N k * qFactorial k * qFactorial (N-k) = qFactorial N := by
  unfold qFactorial gaussian carries
  rw [qfact_eq hk,qfact_eq (Nat.sub_le N k),qfact_eq (le_refl N),prod_filter,
      ← prod_mul_distrib,← prod_mul_distrib]
  refine prod_congr rfl fun d hd ↦ ?_
  have hu := carry_floor k (N-k) (mem_Icc.mp hd).1
  rw [Nat.add_sub_of_le hk] at hu
  rw [hu,pow_add,pow_add]
  split <;> simp

theorem common_monic (N l u : ℕ) : (commonProduct N l u).Monic := by
  exact monic_prod_of_monic _ _ fun d _ ↦ cyclotomic.monic d ℤ

theorem common_dvd_iff (N : ℕ) {l u : ℕ} (hlu : l ≤ u) (p : ℤ[X]) :
    p ∣ commonProduct N l u ↔ ∀ k ∈ Icc l u, p ∣ gaussian N k := by
  rw [← Ideal.mem_span_singleton,← Ideal.span_singleton_le_iff_mem,← interval_ideal N hlu,
    Ideal.span_le]
  constructor
  · intro h k hk
    exact Ideal.mem_span_singleton.mp (h ⟨k,hk,rfl⟩)
  · rintro h _ ⟨k,hk,rfl⟩
    exact Ideal.mem_span_singleton.mpr (h k hk)

end TilingBoxes
