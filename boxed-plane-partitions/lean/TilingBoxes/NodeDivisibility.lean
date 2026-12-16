module

public import TilingBoxes.Difference

@[expose] public section
noncomputable section
namespace TilingBoxes
open Polynomial Finset

def periodProduct (L : ℕ) : ℤ[X] :=
  ∏ d ∈ Icc 1 L, (cyclotomic d ℤ) ^ (if d = 1 then 0 else 1 : ℕ)

def clearing (a b c : ℕ) : ℤ[X] :=
  X^((c+b)*(a+b+c)) * periodProduct (a+b+c-1)

theorem out_ne (a c : ℕ) : Function.Injective (outsideExp a c) := by
  intro i j h
  unfold outsideExp at h
  split_ifs at h <;> omega

theorem out_lt (a b c : ℕ) (j : Fin (c + b)) : outsideExp a c j.val < a+b+c := by
  unfold outsideExp
  split <;> omega

theorem out_self_ne (a b c : ℕ) (j i : Fin (c + b)) (hi : i ≠ j) :
    outsideExp a c j.val ≠ outsideExp a c i.val :=
  fun h ↦ hi (Fin.ext (out_ne a c h.symm))

theorem middle_ne (a b c : ℕ) (l : Fin a) (i : Fin (c + b)) :
    c+l.val ≠ outsideExp a c i.val := by
  unfold outsideExp
  split <;> omega

theorem node_self_ne (a b c : ℕ) (j : Fin (c + b)) :
    nodeProduct a b c j (outsideExp a c j.val) ≠ 0 := by
  refine prod_ne_zero_iff.mpr fun i hi ↦ sub_ne_zero.mpr ?_
  intro h
  exact out_self_ne a b c j i (mem_erase.mp hi).1 (by simpa using congrArg natDegree h)

theorem node_dvd (a b c : ℕ) (j : Fin (c + b)) (l : Fin a) :
    nodeProduct a b c j (outsideExp a c j.val) ∣ clearing a b c * nodeProduct a b c j (c+l.val) := by
  let r := outsideExp a c j.val
  have hr : r < a+b+c := out_lt a b c j
  have h₁ := node_assoc a b c j hr (out_self_ne a b c j)
  have h₂ := node_assoc a b c j (show c+l.val < a+b+c by omega) (fun i _ ↦ middle_ne a b c l i)
  rw [h₁.dvd_iff_dvd_left,(h₂.mul_left (clearing a b c)).dvd_iff_dvd_right,clearing,
    periodProduct,mul_mul_mul_comm,← pow_add,← prod_mul_distrib]
  apply mul_dvd_mul
  · apply pow_dvd_pow
    apply le_trans _ (Nat.le_add_right _ _)
    calc
      _ ≤ ∑ _i ∈ (univ.erase j), (a+b+c) := sum_le_sum fun i _ ↦ (min_le_left _ _).trans hr.le
      _ ≤ _ := by
        rw [sum_const,smul_eq_mul]
        apply Nat.mul_le_mul_right
        simp
  · refine prod_dvd_prod_of_dvd _ _ fun d hd ↦ ?_
    rw [← pow_add]
    apply pow_dvd_pow
    by_cases h : d = 1
    · subst d
      simp [hitWithout,Nat.mod_one]
    · rw [ite_eq_right h,add_comm]
      exact deleted_excess a b c j (c+l.val) d (mem_Icc.mp hd).1

end TilingBoxes
