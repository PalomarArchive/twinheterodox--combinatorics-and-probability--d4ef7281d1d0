module

public import LetacValues.Spread
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace Letac

/-- A non-unit product must have a different product as its complement. -/
def Fits (a c s v w z : ℝ) : Prop :=
  ∃ i ∈ ({1,a,c} : Finset ℝ), ∃ j ∈ ({1,s,v,w} : Finset ℝ), z + i*j = 1 ∧ z ≠ i*j

namespace Test

-- After clearing denominators, positive coefficients in two positive
-- distances to the ends of the interval certify the strict inequalities.

set_option maxHeartbeats 2000000 in
theorem low {a : ℝ} (ha : 0 < a) (hb : 0 < 1-2*a)
    (h : Fits a (2*a^2-a+1) (a/(2*a^2-a+1)) ((1-a*(1-a))/(2*a^2-a+1)) (1-a)
      ((a/(2*a^2-a+1)))) : False := by
  have hd : 0 < (2*a^2-a+1) := (by nlinarith [sq_nonneg (2*a-1)])
  have hu : (2*a^2-a+1) * (2*a^2-a+1)⁻¹ = 1 := mul_inv_cancel₀ hd.ne'
  obtain ⟨i,hi,j,hj,he,hn⟩ := h
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi hj
  rcases hi with hi|hi|hi <;> rcases hj with hj|hj|hj|hj <;> subst i <;> subst j
  · have hpos : 0 < 4 * a^3 + 3 * a^2 * (1-2*a) + a * (1-2*a)^2 := by positivity
    exfalso
    apply hpos.ne'
    simp only [div_eq_mul_inv] at he
    linear_combination (2*a^2-a+1)^2 * he + (-2 * a^3 + a^2 - a) * hu
  · exact (hn (by ring)).elim
  · have hpos : 0 < 4 * a^4 + 7 * a^3 * (1-2*a) + 4 * a^2 * (1-2*a)^2 + a * (1-2*a)^3 := by positivity
    exfalso
    apply hpos.ne'
    simp only [div_eq_mul_inv] at he
    linear_combination (2*a^2-a+1)^2 * he + (-2 * a^4 + a^3 - 3 * a^2 + a - 1) * hu
  · have hpos : 0 < 4 * a^4 * (1-2*a) + 3 * a^3 * (1-2*a)^2 + a^2 * (1-2*a)^3 := by positivity
    exfalso
    apply hpos.ne'
    simp only [div_eq_mul_inv] at he
    linear_combination (2*a^2-a+1)^2 * he + (-2 * a^3 + a^2 - a) * hu
  · have hpos : 0 < 12 * a^4 * (1-2*a) + 21 * a^3 * (1-2*a)^2 + 16 * a^2 * (1-2*a)^3 + 6 * a * (1-2*a)^4 + (1-2*a)^5 := by positivity
    exfalso
    apply hpos.ne'
    simp only [div_eq_mul_inv] at he
    linear_combination -(2*a^2-a+1)^2 * he + (2 * a^3 - a^2 + a) * hu
  · have hpos : 0 < 4 * a^4 + 11 * a^3 * (1-2*a) + 11 * a^2 * (1-2*a)^2 + 5 * a * (1-2*a)^3 + (1-2*a)^4 := by positivity
    exfalso
    apply hpos.ne'
    simp only [div_eq_mul_inv] at he
    linear_combination -(2*a^2-a+1)^2 * he + (2 * a^4 + a^3 + a) * hu
  · have hpos : 0 < 4 * a^5 + 15 * a^4 * (1-2*a) + 22 * a^3 * (1-2*a)^2 + 16 * a^2 * (1-2*a)^3 + 6 * a * (1-2*a)^4 + (1-2*a)^5 := by positivity
    exfalso
    apply hpos.ne'
    simp only [div_eq_mul_inv] at he
    linear_combination -(2*a^2-a+1)^2 * he + (2 * a^5 - 3 * a^4 + 6 * a^3 - 3 * a^2 + 2 * a) * hu
  · have hpos : 0 < 16 * a^6 + 48 * a^5 * (1-2*a) + 71 * a^4 * (1-2*a)^2 + 59 * a^3 * (1-2*a)^3 + 29 * a^2 * (1-2*a)^4 + 8 * a * (1-2*a)^5 + (1-2*a)^6 := by positivity
    exfalso
    apply hpos.ne'
    simp only [div_eq_mul_inv] at he
    linear_combination -(2*a^2-a+1)^2 * he + (2 * a^3 - a^2 + a) * hu
  · have hpos : 0 < 32 * a^6 + 56 * a^5 * (1-2*a) + 44 * a^4 * (1-2*a)^2 + 17 * a^3 * (1-2*a)^3 + 3 * a^2 * (1-2*a)^4 := by positivity
    exfalso
    apply hpos.ne'
    simp only [div_eq_mul_inv] at he
    linear_combination (2*a^2-a+1)^2 * he + (-2 * a^3 + a^2 - a) * hu
  · have hpos : 0 < 12 * a^4 * (1-2*a) + 21 * a^3 * (1-2*a)^2 + 16 * a^2 * (1-2*a)^3 + 6 * a * (1-2*a)^4 + (1-2*a)^5 := by positivity
    exfalso
    apply hpos.ne'
    simp only [div_eq_mul_inv] at he
    linear_combination -(2*a^2-a+1)^2 * he + (4 * a^5 - 4 * a^4 + 7 * a^3 - 3 * a^2 + 2 * a) * hu
  · have hpos : 0 < 16 * a^6 + 32 * a^5 * (1-2*a) + 27 * a^4 * (1-2*a)^2 + 11 * a^3 * (1-2*a)^3 + 2 * a^2 * (1-2*a)^4 := by positivity
    exfalso
    apply hpos.ne'
    simp only [div_eq_mul_inv] at he
    linear_combination (2*a^2-a+1)^2 * he + (-4 * a^6 + 8 * a^5 - 13 * a^4 + 9 * a^3 - 7 * a^2 + 2 * a - 1) * hu
  · have hpos : 0 < 12 * a^5 * (1-2*a)^2 + 21 * a^4 * (1-2*a)^3 + 16 * a^3 * (1-2*a)^4 + 6 * a^2 * (1-2*a)^5 + a * (1-2*a)^6 := by positivity
    exfalso
    apply hpos.ne'
    simp only [div_eq_mul_inv] at he
    linear_combination -(2*a^2-a+1)^2 * he + (2 * a^3 - a^2 + a) * hu

set_option maxHeartbeats 2000000 in
theorem high {a : ℝ} (ha : 0 < a) (hb : 0 < 2*a-1) (hc : 0 < 1-a)
    (ht : 2 * a^3 - 2 * a^2 + 2 * a - 1 ≠ 0)
    (h : Fits a ((1-a)/(2*a^2-2*a+1)) (1-a) (1-a*(1-a)) (a^2/(2*a^2-2*a+1))
      (((1-a)/(2*a^2-2*a+1)) * (a^2/(2*a^2-2*a+1)))) : 4 * a^3 - 5 * a^2 + 3 * a - 1 = 0 := by
  have hd : 0 < (2*a^2-2*a+1) := (by nlinarith [sq_nonneg (2*a-1)])
  have hu : (2*a^2-2*a+1) * (2*a^2-2*a+1)⁻¹ = 1 := mul_inv_cancel₀ hd.ne'
  obtain ⟨i,hi,j,hj,he,hn⟩ := h
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi hj
  rcases hi with hi|hi|hi <;> rcases hj with hj|hj|hj|hj <;> subst i <;> subst j
  · have hpos : 0 < (2*a-1)^2 * (1-a) + 2 * (2*a-1) * (1-a)^2 + (1-a)^3 := by positivity
    exfalso
    apply hpos.ne'
    simp only [div_eq_mul_inv] at he
    linear_combination (2*a^2-2*a+1)^2 * he + (2 * a^5 * (2*a^2-2*a+1)⁻¹ - 4 * a^4 * (2*a^2-2*a+1)⁻¹ + 3 * a^3 * (2*a^2-2*a+1)⁻¹ + a^3 - a^2 * (2*a^2-2*a+1)⁻¹ - a^2) * hu
  · have hpos : 0 < (2*a-1)^5 + 4 * (2*a-1)^4 * (1-a) + 6 * (2*a-1)^3 * (1-a)^2 + 3 * (2*a-1)^2 * (1-a)^3 := by positivity
    exfalso
    apply hpos.ne'
    simp only [div_eq_mul_inv] at he
    linear_combination -(2*a^2-2*a+1)^2 * he + (-2 * a^5 * (2*a^2-2*a+1)⁻¹ + 4 * a^4 * (2*a^2-2*a+1)⁻¹ - 3 * a^3 * (2*a^2-2*a+1)⁻¹ - a^3 + a^2 * (2*a^2-2*a+1)⁻¹ + a^2) * hu
  · have hpos : 0 < 3 * (2*a-1)^4 * (1-a)^2 + 13 * (2*a-1)^3 * (1-a)^3 + 22 * (2*a-1)^2 * (1-a)^4 + 16 * (2*a-1) * (1-a)^5 + 4 * (1-a)^6 := by positivity
    exfalso
    apply hpos.ne'
    simp only [div_eq_mul_inv] at he
    linear_combination (2*a^2-2*a+1)^2 * he + (2 * a^5 * (2*a^2-2*a+1)⁻¹ - 4 * a^4 * (2*a^2-2*a+1)⁻¹ + 3 * a^3 * (2*a^2-2*a+1)⁻¹ + a^3 - a^2 * (2*a^2-2*a+1)⁻¹ - a^2) * hu
  · have hpos : 0 < (2*a-1)^3 * (1-a) + 3 * (2*a-1)^2 * (1-a)^2 + 3 * (2*a-1) * (1-a)^3 := by positivity
    exfalso
    apply hpos.ne'
    simp only [div_eq_mul_inv] at he
    linear_combination (2*a^2-2*a+1)^2 * he + (2 * a^5 * (2*a^2-2*a+1)⁻¹ - 4 * a^4 * (2*a^2-2*a+1)⁻¹ - 2 * a^4 + 3 * a^3 * (2*a^2-2*a+1)⁻¹ + 3 * a^3 - a^2 * (2*a^2-2*a+1)⁻¹ - 2 * a^2) * hu
  · have hpos : 0 < 2 * (2*a-1)^3 * (1-a)^2 + 5 * (2*a-1)^2 * (1-a)^3 + 4 * (2*a-1) * (1-a)^4 := by positivity
    exfalso
    apply hpos.ne'
    simp only [div_eq_mul_inv] at he
    linear_combination (2*a^2-2*a+1)^2 * he + (2 * a^5 * (2*a^2-2*a+1)⁻¹ - 4 * a^4 * (2*a^2-2*a+1)⁻¹ + 3 * a^3 * (2*a^2-2*a+1)⁻¹ + a^3 - a^2 * (2*a^2-2*a+1)⁻¹ - a^2) * hu
  · have hpos : 0 < (2*a-1)^6 + 6 * (2*a-1)^5 * (1-a) + 15 * (2*a-1)^4 * (1-a)^2 + 19 * (2*a-1)^3 * (1-a)^3 + 14 * (2*a-1)^2 * (1-a)^4 + 8 * (2*a-1) * (1-a)^5 + 4 * (1-a)^6 := by positivity
    exfalso
    apply hpos.ne'
    simp only [div_eq_mul_inv] at he
    linear_combination -(2*a^2-2*a+1)^2 * he + (-2 * a^5 * (2*a^2-2*a+1)⁻¹ + 4 * a^4 * (2*a^2-2*a+1)⁻¹ - 3 * a^3 * (2*a^2-2*a+1)⁻¹ - a^3 + a^2 * (2*a^2-2*a+1)⁻¹ + a^2) * hu
  · have hpos : 0 < (1-a) := by positivity
    have hz := mul_ne_zero (pow_ne_zero 2 ht) hpos.ne'
    exfalso
    apply hz
    simp only [div_eq_mul_inv] at he
    linear_combination -(2*a^2-2*a+1)^2 * he + (-2 * a^5 * (2*a^2-2*a+1)⁻¹ + 4 * a^4 * (2*a^2-2*a+1)⁻¹ - 3 * a^3 * (2*a^2-2*a+1)⁻¹ - a^3 + a^2 * (2*a^2-2*a+1)⁻¹ + a^2) * hu
  · have hpos : 0 < (1-a)^2 := by positivity
    have hz := mul_ne_zero (pow_ne_zero 1 ht) hpos.ne'
    exfalso
    apply hz
    simp only [div_eq_mul_inv] at he
    linear_combination (2*a^2-2*a+1)^2 * he + (2 * a^5 * (2*a^2-2*a+1)⁻¹ - 2 * a^5 - 4 * a^4 * (2*a^2-2*a+1)⁻¹ + 2 * a^4 + 3 * a^3 * (2*a^2-2*a+1)⁻¹ - a^2 * (2*a^2-2*a+1)⁻¹ - a^2) * hu
  · have hq : -4 * a^4 + 5 * a^3 - 3 * a^2 + a = 0 := by
      simp only [div_eq_mul_inv] at he
      linear_combination (2*a^2-2*a+1)^2 * he + (2 * a^5 * (2*a^2-2*a+1)⁻¹ - 4 * a^4 * (2*a^2-2*a+1)⁻¹ + 3 * a^3 * (2*a^2-2*a+1)⁻¹ + 3 * a^3 - a^2 * (2*a^2-2*a+1)⁻¹ - 5 * a^2 + 3 * a - 1) * hu
    apply mul_left_cancel₀ ha.ne'
    rw [mul_zero]
    linarith only [hq]
  · have hpos : 0 < (2*a-1)^4 + 3 * (2*a-1)^3 * (1-a) + 3 * (2*a-1)^2 * (1-a)^2 + (2*a-1) * (1-a)^3 := by positivity
    exfalso
    apply hpos.ne'
    simp only [div_eq_mul_inv] at he
    linear_combination -(2*a^2-2*a+1)^2 * he + (-2 * a^5 * (2*a^2-2*a+1)⁻¹ + 4 * a^4 * (2*a^2-2*a+1)⁻¹ + 2 * a^4 - 3 * a^3 * (2*a^2-2*a+1)⁻¹ - 7 * a^3 + a^2 * (2*a^2-2*a+1)⁻¹ + 8 * a^2 - 4 * a + 1) * hu
  · have hpos : 0 < (2*a-1)^2 + 2 * (2*a-1) * (1-a) + (1-a)^2 := by positivity
    have hz := mul_ne_zero (pow_ne_zero 1 ht) hpos.ne'
    exfalso
    apply hz
    simp only [div_eq_mul_inv] at he
    linear_combination -(2*a^2-2*a+1)^2 * he + (-2 * a^5 * (2*a^2-2*a+1)⁻¹ - 2 * a^5 + 4 * a^4 * (2*a^2-2*a+1)⁻¹ + 6 * a^4 - 3 * a^3 * (2*a^2-2*a+1)⁻¹ - 10 * a^3 + a^2 * (2*a^2-2*a+1)⁻¹ + 9 * a^2 - 4 * a + 1) * hu
  · exact (hn rfl).elim

set_option maxHeartbeats 2000000 in
theorem cubic {a : ℝ} (_ha : 0 < a)
    (hp : 4 * a^3 - 5 * a^2 + 3 * a - 1 = 0)
    (h : Fits a ((1-a)/(2*a^2-2*a+1)) (1-a) (1-a*(1-a)) (a^2/(2*a^2-2*a+1))
      (a * (1-a*(1-a)))) : False := by
  have hd : 0 < (2*a^2-2*a+1) := (by nlinarith [sq_nonneg (2*a-1)])
  have hu : (2*a^2-2*a+1) * (2*a^2-2*a+1)⁻¹ = 1 := mul_inv_cancel₀ hd.ne'
  obtain ⟨i,hi,j,hj,he,hn⟩ := h
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi hj
  rcases hi with hi|hi|hi <;> rcases hj with hj|hj|hj|hj <;> subst i <;> subst j
  · have hq : 4 * a^7 - 12 * a^6 + 20 * a^5 - 20 * a^4 + 13 * a^3 - 5 * a^2 + a = 0 := by
      linear_combination (2*a^2-2*a+1)^2 * he
    have hz : (2 : ℝ) = 0 := by
      calc
        _ = (-36 * a^6 + 48 * a^5 - 32 * a^4 - 28 * a^3 + 39 * a^2 - 22 * a - 2) * (4 * a^3 - 5 * a^2 + 3 * a - 1) +
            (36 * a^2 + 15 * a - 16) * (4 * a^7 - 12 * a^6 + 20 * a^5 - 20 * a^4 + 13 * a^3 - 5 * a^2 + a) := by ring
        _ = 0 := by rw [hp,hq]; ring
    norm_num at hz
  · have hq : 4 * a^7 - 12 * a^6 + 16 * a^5 - 12 * a^4 + 5 * a^3 - a^2 = 0 := by
      linear_combination (2*a^2-2*a+1)^2 * he
    have hz : (1 : ℝ) = 0 := by
      calc
        _ = (20 * a^6 - 20 * a^5 - 4 * a^4 + 12 * a^3 - 3 * a^2 - 3 * a - 1) * (4 * a^3 - 5 * a^2 + 3 * a - 1) +
            (-20 * a^2 - 15 * a - 1) * (4 * a^7 - 12 * a^6 + 16 * a^5 - 12 * a^4 + 5 * a^3 - a^2) := by ring
        _ = 0 := by rw [hp,hq]; ring
    norm_num at hz
  · have hq : 4 * a^7 - 8 * a^6 + 8 * a^5 - 4 * a^4 + a^3 = 0 := by
      linear_combination (2*a^2-2*a+1)^2 * he
    have hz : (1 : ℝ) = 0 := by
      calc
        _ = (16 * a^6 - 12 * a^5 - 12 * a^4 + 16 * a^3 - 4 * a^2 - 3 * a - 1) * (4 * a^3 - 5 * a^2 + 3 * a - 1) +
            (17 - 16 * a^2) * (4 * a^7 - 8 * a^6 + 8 * a^5 - 4 * a^4 + a^3) := by ring
        _ = 0 := by rw [hp,hq]; ring
    norm_num at hz
  · have hq : 4 * a^7 - 12 * a^6 + 20 * a^5 - 22 * a^4 + 19 * a^3 - 12 * a^2 + 5 * a - 1 = 0 := by
      simp only [div_eq_mul_inv] at he
      linear_combination (2*a^2-2*a+1)^2 * he + (-2 * a^4 + 2 * a^3 - a^2) * hu
    have hz : (47 : ℝ) = 0 := by
      calc
        _ = (-604 * a^6 + 1468 * a^5 - 2352 * a^4 + 2346 * a^3 - 2001 * a^2 + 1044 * a - 434) * (4 * a^3 - 5 * a^2 + 3 * a - 1) +
            (604 * a^2 - 411 * a + 387) * (4 * a^7 - 12 * a^6 + 20 * a^5 - 22 * a^4 + 19 * a^3 - 12 * a^2 + 5 * a - 1) := by ring
        _ = 0 := by rw [hp,hq]; ring
    norm_num at hz
  · have hq : 4 * a^7 - 12 * a^6 + 24 * a^5 - 32 * a^4 + 29 * a^3 - 17 * a^2 + 6 * a - 1 = 0 := by
      linear_combination (2*a^2-2*a+1)^2 * he
    have hz : (11 : ℝ) = 0 := by
      calc
        _ = (-172 * a^6 + 312 * a^5 - 620 * a^4 + 612 * a^3 - 471 * a^2 + 200 * a - 85) * (4 * a^3 - 5 * a^2 + 3 * a - 1) +
            (172 * a^2 - 11 * a + 74) * (4 * a^7 - 12 * a^6 + 24 * a^5 - 32 * a^4 + 29 * a^3 - 17 * a^2 + 6 * a - 1) := by ring
        _ = 0 := by rw [hp,hq]; ring
    norm_num at hz
  · have hq : 4 * a^7 - 16 * a^6 + 32 * a^5 - 40 * a^4 + 33 * a^3 - 18 * a^2 + 6 * a - 1 = 0 := by
      linear_combination (2*a^2-2*a+1)^2 * he
    have hz : (2 : ℝ) = 0 := by
      calc
        _ = (104 * a^6 - 372 * a^5 + 668 * a^4 - 728 * a^3 + 494 * a^2 - 197 * a + 33) * (4 * a^3 - 5 * a^2 + 3 * a - 1) +
            (-104 * a^2 + 86 * a - 35) * (4 * a^7 - 16 * a^6 + 32 * a^5 - 40 * a^4 + 33 * a^3 - 18 * a^2 + 6 * a - 1) := by ring
        _ = 0 := by rw [hp,hq]; ring
    norm_num at hz
  · exact (hn rfl).elim
  · have hq : 4 * a^7 - 12 * a^6 + 22 * a^5 - 26 * a^4 + 22 * a^3 - 13 * a^2 + 5 * a - 1 = 0 := by
      simp only [div_eq_mul_inv] at he
      linear_combination (2*a^2-2*a+1)^2 * he + (-2 * a^5 + 2 * a^4 - a^3) * hu
    have hz : (2 : ℝ) = 0 := by
      calc
        _ = (-108 * a^6 + 260 * a^5 - 454 * a^4 + 462 * a^3 - 364 * a^2 + 171 * a - 55) * (4 * a^3 - 5 * a^2 + 3 * a - 1) +
            (108 * a^2 - 71 * a + 53) * (4 * a^7 - 12 * a^6 + 22 * a^5 - 26 * a^4 + 22 * a^3 - 13 * a^2 + 5 * a - 1) := by ring
        _ = 0 := by rw [hp,hq]; ring
    norm_num at hz
  · have hq : 4 * a^7 - 12 * a^6 + 20 * a^5 - 24 * a^4 + 19 * a^3 - 9 * a^2 + 2 * a = 0 := by
      simp only [div_eq_mul_inv] at he
      linear_combination (2*a^2-2*a+1)^2 * he + (2 * a^3 - 4 * a^2 + 3 * a - 1) * hu
    have hz : (17 : ℝ) = 0 := by
      calc
        _ = (-1276 * a^6 + 2868 * a^5 - 4176 * a^4 + 4440 * a^3 - 2637 * a^2 + 815 * a - 17) * (4 * a^3 - 5 * a^2 + 3 * a - 1) +
            (1276 * a^2 - 635 * a + 433) * (4 * a^7 - 12 * a^6 + 20 * a^5 - 24 * a^4 + 19 * a^3 - 9 * a^2 + 2 * a) := by ring
        _ = 0 := by rw [hp,hq]; ring
    norm_num at hz
  · have hq : 4 * a^7 - 12 * a^6 + 20 * a^5 - 22 * a^4 + 15 * a^3 - 6 * a^2 + a = 0 := by
      simp only [div_eq_mul_inv] at he
      linear_combination (2*a^2-2*a+1)^2 * he + (-2 * a^4 + 6 * a^3 - 7 * a^2 + 4 * a - 1) * hu
    have hz : (23 : ℝ) = 0 := by
      calc
        _ = (484 * a^6 - 1232 * a^5 + 1952 * a^4 - 1942 * a^3 + 1133 * a^2 - 349 * a - 23) * (4 * a^3 - 5 * a^2 + 3 * a - 1) +
            (-484 * a^2 + 385 * a - 280) * (4 * a^7 - 12 * a^6 + 20 * a^5 - 22 * a^4 + 15 * a^3 - 6 * a^2 + a) := by ring
        _ = 0 := by rw [hp,hq]; ring
    norm_num at hz
  · have hq : 4 * a^7 - 12 * a^6 + 18 * a^5 - 18 * a^4 + 12 * a^3 - 5 * a^2 + a = 0 := by
      simp only [div_eq_mul_inv] at he
      linear_combination (2*a^2-2*a+1)^2 * he + (2 * a^5 - 6 * a^4 + 9 * a^3 - 8 * a^2 + 4 * a - 1) * hu
    have hz : (1 : ℝ) = 0 := by
      calc
        _ = (232 * a^6 - 548 * a^5 + 700 * a^4 - 606 * a^3 + 316 * a^2 - 92 * a - 1) * (4 * a^3 - 5 * a^2 + 3 * a - 1) +
            (-232 * a^2 + 142 * a - 89) * (4 * a^7 - 12 * a^6 + 18 * a^5 - 18 * a^4 + 12 * a^3 - 5 * a^2 + a) := by ring
        _ = 0 := by rw [hp,hq]; ring
    norm_num at hz
  · have hq : 4 * a^7 - 12 * a^6 + 20 * a^5 - 24 * a^4 + 20 * a^3 - 12 * a^2 + 5 * a - 1 = 0 := by
      simp only [div_eq_mul_inv] at he
      linear_combination (2*a^2-2*a+1)^2 * he + (2 * a^5 * (2*a^2-2*a+1)⁻¹ - 4 * a^4 * (2*a^2-2*a+1)⁻¹ + 3 * a^3 * (2*a^2-2*a+1)⁻¹ + a^3 - a^2 * (2*a^2-2*a+1)⁻¹ - a^2) * hu
    have hz : (1 : ℝ) = 0 := by
      calc
        _ = (1092 * a^6 - 2520 * a^5 + 3712 * a^4 - 3976 * a^3 + 2700 * a^2 - 1400 * a + 393) * (4 * a^3 - 5 * a^2 + 3 * a - 1) +
            (-1092 * a^2 + 609 * a - 394) * (4 * a^7 - 12 * a^6 + 20 * a^5 - 24 * a^4 + 20 * a^3 - 12 * a^2 + 5 * a - 1) := by ring
        _ = 0 := by rw [hp,hq]; ring
    norm_num at hz

end Test
end Letac
