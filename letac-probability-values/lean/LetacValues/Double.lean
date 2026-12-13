module

public import LetacValues.Fill
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section
noncomputable section
namespace Letac
open Finset
variable {a b : ℝ} {B : Die} {S T : Finset ℤ}

/-- The two predecessor sums in Lemma 5 suffice. Only the two weights and
the integrality of a enter the proof. -/
theorem two_rows (ha : 0 < a ∧ a < 1) (hi : IsIntegral ℤ a) (hab : a+b=1)
    (hs : ∀ i ∈ S, B.weight i = a ∨ B.weight i = b)
    (ht : ∀ i ∈ T, B.weight i = a ∨ B.weight i = b)
    (e : a*a + ∑ i ∈ S, B.weight i = 1)
    (f : a*b + ∑ i ∈ T, B.weight i = 1) :
    a^2=b ∧ a = (Real.sqrt 5-1)/2 := by
  have hb : 0 < b ∧ b < 1 := by constructor <;> linarith [ha.1,ha.2]
  have hn : a ≠ b := fun he ↦ integral_not_half hi (by rwa [← he] at hab)
  rw [sum_congr rfl (only_one_kind ha hb hab hn hs e),sum_const,nsmul_eq_mul] at e
  have any : ∃ j ∈ T, B.weight j=b := by
    by_contra! no
    have pure (i) (m : i ∈ T) := (ht i m).resolve_right (no i m)
    rw [sum_congr rfl pure,sum_const,nsmul_eq_mul] at f
    apply no_ratio ha hi (S.card+T.card+1) 2 (by decide)
    push_cast
    nlinarith
  obtain ⟨j,hj,he⟩ := any
  have pure (i) (m : i ∈ T) : B.weight i=b := by
    rcases ht i m with h|h
    · have ne : i ≠ j := fun e ↦ hn (h.symm.trans (e.symm ▸ he))
      have pos (k) (hk : k ∈ T) : 0 ≤ B.weight k := by
        rcases ht k hk with h|h <;> linarith [ha.1,hb.1]
      have bound := sum_le_sum_of_subset_of_nonneg
        (insert_subset m (singleton_subset_iff.mpr hj)) (fun z hz _ ↦ pos z hz)
      rw [sum_pair ne,h,he] at bound
      linarith [mul_pos ha.1 hb.1]
    exact h
  rw [sum_congr rfl pure,sum_const,nsmul_eq_mul] at f
  have ne : S.card ≠ 0 := by
    intro eq
    rw [eq,Nat.cast_zero,zero_mul] at e
    nlinarith [mul_lt_of_lt_one_right ha.1 ha.2,ha.2]
  have ge : 2 ≤ T.card := by
    by_contra! hl
    have le : (T.card:ℝ) ≤ 1 := by exact_mod_cast (show T.card ≤ 1 by omega)
    nlinarith [mul_le_of_le_one_left hb.1.le le,sq_pos_of_pos ha.1]
  have s : (1:ℝ) ≤ S.card := by exact_mod_cast (show 1 ≤ S.card by omega)
  have t : (2:ℝ) ≤ T.card := by exact_mod_cast ge
  have sq : a^2=b := by
    apply le_antisymm
    · nlinarith [mul_le_mul_of_nonneg_right s ha.1.le]
    · nlinarith [mul_le_mul_of_nonneg_right t hb.1.le]
  refine ⟨sq,?_⟩
  have hr := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  have : 2*a+1 = Real.sqrt 5 := by
    apply (sq_eq_sq₀ (by linarith [ha.1]) (Real.sqrt_nonneg _)).mp
    nlinarith
  linarith

end Letac
